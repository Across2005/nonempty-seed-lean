"""Reproducible Lean verification and axiom audit for the Non-Empty Seed formalization.

Default usage (inside a standalone checkout with Mathlib fetched via Lake):
    lake update
    lake exe cache get
    python verify.py

Also supports compiling against an existing built Mathlib Lake project via LEAN_PATH:
    MATHLIB_PROJECT_DIR=/path/to/mathlib-project python verify.py
    LAKE_BIN=/path/to/lake python verify.py
"""

import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT_DIR = ROOT / "verification"
OUT_DIR.mkdir(exist_ok=True)

MODULES = [
    ("QnPeano", "NonEmptySeed"),
    ("QnEncodings", "NonEmptySeed"),
    ("SetTheoryCore", "SetTheoryCore"),
    ("PhysicsAlgebra", "PhysicsAlgebra"),
    ("MeasurementAndKraus", "MeasurementKraus"),
    ("QuantumStructures", "QuantumStructures"),
    ("SupplementaryMath", "SupplementaryMath"),
]

THEOREM_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_\'.!?]+)",
    re.M,
)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lake() -> str:
    env_lake = os.environ.get("LAKE_BIN")
    if env_lake and Path(env_lake).exists():
        return env_lake
    found = shutil.which("lake")
    if found:
        return found
    home_lake = Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
    if home_lake.exists():
        return str(home_lake)
    raise RuntimeError("lake executable not found; set LAKE_BIN or add ~/.elan/bin to PATH")


LAKE = find_lake()


def strip_comments(text: str) -> str:
    out = []
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def get_env() -> dict:
    env = os.environ.copy()
    proj = os.environ.get("MATHLIB_PROJECT_DIR")
    if proj:
        # Run `lake env` from the already-materialized Mathlib project to avoid network fetch.
        lp = subprocess.run(
            [LAKE, "env", "printenv", "LEAN_PATH"],
            cwd=proj, capture_output=True, text=True,
            encoding="utf-8", errors="replace", check=True,
        ).stdout.strip()
        env["LEAN_PATH"] = str(ROOT) + os.pathsep + lp
        env["_VERIFY_CWD"] = proj
    return env


def run_lean(src: Path, env: dict, emit_olean: bool = True, out_path: Path | None = None):
    cmd = [LAKE, "env", "lean", f"--root={ROOT}"]
    if emit_olean:
        olean = out_path or src.with_suffix(".olean")
        cmd += ["-o", str(olean)]
    cmd.append(str(src))
    cwd_dir = env.get("_VERIFY_CWD", str(ROOT))
    call_env = {k: val for k, val in env.items() if not k.startswith("_VERIFY_")}
    r = subprocess.run(
        cmd, cwd=cwd_dir, env=call_env,
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if emit_olean and out_path is not None:
        for ext in (".ilean", ".olean.hash", ".ilean.hash", ".trace"):
            side = Path(str(out_path)[: -len(".olean")] + ext)
            if side.exists():
                side.unlink()
    return r


def main():
    t0 = time.time()
    env = get_env()
    log_lines = []
    summary = {
        "lean_toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "mathlib_git_rev": "3b2fec77445bc056c5a530b305e8b8bdeceb4d33",
        "modules": [],
        "total_public_theorems": 0,
        "sorry_count": 0,
        "axiom_declarations": 0,
        "axioms_observed": [],
        "sorryAx": 0,
    }

    all_axioms = set()
    tmp_build = OUT_DIR / "olean"
    tmp_build.mkdir(exist_ok=True)

    for mod, ns in MODULES:
        src = ROOT / f"{mod}.lean"
        raw = src.read_text(encoding="utf-8")
        code = strip_comments(raw)
        sorry_hits = re.findall(r"\b(sorry|admit)\b", code)
        axiom_decls = re.findall(r"^\s*axiom\s+", code, re.M)
        summary["sorry_count"] += len(sorry_hits)
        summary["axiom_declarations"] += len(axiom_decls)
        names = THEOREM_RE.findall(code)

        r = run_lean(src, env, emit_olean=True, out_path=tmp_build / f"{mod}.olean")
        # Ensure downstream imports resolve freshly built oleans from tmp_build first
        env["LEAN_PATH"] = str(tmp_build) + os.pathsep + (env.get("LEAN_PATH") or "")
        out = (r.stdout or "") + (r.stderr or "")
        warn_count = out.count("warning:")
        entry = {
            "module": mod,
            "namespace": ns,
            "exit_code": r.returncode,
            "sorry_or_admit_tokens": len(sorry_hits),
            "axiom_declarations": len(axiom_decls),
            "warnings": warn_count,
            "public_theorems": len(names),
            "theorem_names": [f"{ns}.{nm}" for nm in names],
            "output": out.strip(),
        }
        summary["modules"].append(entry)
        log_lines.append(
            f"=== {mod}: exit={r.returncode}, warnings={warn_count}, "
            f"public_thms={len(names)}, sorry_tokens={len(sorry_hits)}, axiom_decls={len(axiom_decls)} ==="
        )
        if out.strip():
            log_lines.append(out.strip())
        summary["total_public_theorems"] += len(names)

        if r.returncode != 0 or warn_count != 0 or sorry_hits or axiom_decls:
            (OUT_DIR / "verify_all_log.txt").write_text("\n".join(log_lines), encoding="utf-8")
            print("\n".join(log_lines[-12:]))
            sys.exit(1)

    all_src = ROOT / "AllVerified.lean"
    r_all = run_lean(all_src, env, emit_olean=True, out_path=tmp_build / "AllVerified.olean")
    summary["all_verified_exit_code"] = r_all.returncode
    summary["all_verified_output"] = ((r_all.stdout or "") + (r_all.stderr or "")).strip()
    log_lines.append(f"=== AllVerified: exit={r_all.returncode}, output={summary['all_verified_output']!r} ===")

    ax_lines = [
        "-- Auto-generated by verify.py: axiom audit of ALL public theorems",
        "import QnPeano",
        "import QnEncodings",
        "import SetTheoryCore",
        "import PhysicsAlgebra",
        "import MeasurementAndKraus",
        "import QuantumStructures",
        "import SupplementaryMath",
        "",
    ]
    for entry in summary["modules"]:
        for fullname in entry["theorem_names"]:
            ax_lines.append(f"#print axioms {fullname}")
    ax_src = ROOT / "AxiomCheck.lean"
    ax_src.write_text("\n".join(ax_lines) + "\n", encoding="utf-8")

    r_ax = run_lean(ax_src, env, emit_olean=False)
    ax_out = (r_ax.stdout or "") + (r_ax.stderr or "")
    (OUT_DIR / "axiom_check_output.txt").write_text(ax_out, encoding="utf-8")
    log_lines.append(f"=== AxiomCheck: exit={r_ax.returncode} ===")

    axiom_lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", ax_out)
    none_count = len(re.findall(r"does not depend on any axioms", ax_out))
    audited_results = len(axiom_lists) + none_count
    per_thm_axioms = {}
    for m in re.finditer(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        ax_out,
    ):
        name = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",")] if m.group(2) else []
        per_thm_axioms[name] = sorted(axs)
        all_axioms.update(axs)

    summary["axioms_observed"] = sorted(all_axioms)
    summary["axiom_audit_exit_code"] = r_ax.returncode
    summary["axiom_results_parsed"] = audited_results
    summary["theorems_without_axioms"] = none_count
    summary["sorryAx"] = 1 if ("sorryAx" in ax_out) else 0
    summary["per_theorem_axioms"] = per_thm_axioms
    summary["elapsed_seconds"] = round(time.time() - t0, 2)

    # Clean temporary oleans (only JSON/log evidence is kept)
    for f in tmp_build.iterdir():
        f.unlink()
    tmp_build.rmdir()

    ok = (
        r_ax.returncode == 0
        and r_all.returncode == 0
        and summary["all_verified_output"] == ""
        and audited_results == summary["total_public_theorems"]
        and summary["sorry_count"] == 0
        and summary["axiom_declarations"] == 0
        and summary["sorryAx"] == 0
        and all_axioms.issubset(ALLOWED_AXIOMS)
    )
    summary["ok"] = ok
    (OUT_DIR / "axiom_audit_summary.json").write_text(
        json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    (OUT_DIR / "verify_all_log.txt").write_text("\n".join(log_lines), encoding="utf-8")
    print(json.dumps({k: summary[k] for k in [
        "total_public_theorems", "sorry_count", "axiom_declarations", "axioms_observed",
        "axiom_results_parsed", "theorems_without_axioms", "sorryAx", "ok", "elapsed_seconds"
    ]}, ensure_ascii=False, indent=2))
    if not ok:
        sys.exit(2)


if __name__ == "__main__":
    main()
