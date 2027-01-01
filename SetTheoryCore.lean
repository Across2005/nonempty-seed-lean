import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Set-theoretic core results (§4.1, §5.1, §5.3, §7.1, §7.2)

Self-contained Lean proofs of:
- Cantor power-set theorem on types (`Set α` diagonal, injection and cardinal `κ < 2^κ`) and inside `ZFSet`;
- Cantor's exact triangular pairing formula `π₂(m,n) = (m+n)(m+n+1)/2 + n` is a bijection `ℕ×ℕ ≃ ℕ`;
- Russell paradox on `ZFSet` via separation (`sep`) ruling out a universal set;
- power-set set-bound (`powerset x ∉ x`) and strict cardinal growth, unbounded power-set tower;
- ordinal unboundedness, natural-number process unboundedness and minimal inductive set on `ℕ`;
- continuum cardinality notation and the fact `ℵ₀ < 2^ℵ₀` holds independently of CH.

Note: Gödel's and Cohen's independence proofs of CH themselves are large metatheoretic constructions
and are cited in the paper (not re-proved from scratch here). The Cantor inequality that is used
in the paper's multiverse arguments is proved unconditionally below.
-/

open Classical Cardinal
open scoped Cardinal

universe u

namespace SetTheoryCore

/-! ### Cantor power-set theorem on arbitrary types -/

/-- No surjection from `α` into `Set α` (diagonal set `D = {x | x ∉ f x}`). -/
theorem cantor_no_surjective_set (f : α → Set α) : ¬ Function.Surjective f := by
  intro hsurj
  let D : Set α := {x | x ∉ f x}
  obtain ⟨d, hd⟩ := hsurj D
  have hiff : d ∈ D ↔ d ∉ f d := Iff.rfl
  rw [hd] at hiff
  by_cases h : d ∈ D
  · exact (hiff.mp h) h
  · exact h (hiff.mpr h)

/-- `a ↦ {a}` is an injective map into the power set. -/
theorem singleton_into_powerset_injective : Function.Injective (fun a : α => ({a} : Set α)) := by
  intro a b h
  change ({a} : Set α) = {b} at h
  have ha : a ∈ ({a} : Set α) := by simp
  have hb : a ∈ ({b} : Set α) := by rw [← h]; exact ha
  simpa using hb

/-- Cardinal form: `κ < 2^κ` for every `Cardinal` (Mathlib's `Cardinal.cantor`). -/
theorem cardinal_lt_two_power (κ : Cardinal.{u}) : κ < 2 ^ κ :=
  Cardinal.cantor κ

/-- Cantor's inequality for finite-cardinality type levels: `#α < #(Set α)` via lift-free Mathlib instance. -/
theorem mk_type_lt_power_set (α : Type u) : Cardinal.mk α < Cardinal.mk (Set α) := by
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _

/-! ### Power-set tower and cardinal exponentiation -/

noncomputable def powIter (κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => κ
  | n + 1 => 2 ^ (powIter κ n)

theorem powIter_zero (κ : Cardinal.{u}) : powIter κ 0 = κ := by rw [powIter]
theorem powIter_succ (κ : Cardinal.{u}) (n : ℕ) : powIter κ (n + 1) = 2 ^ (powIter κ n) := by
  rw [powIter]

theorem powIter_lt_succ (κ : Cardinal.{u}) (n : ℕ) : powIter κ n < powIter κ (n + 1) := by
  rw [powIter_succ]
  exact Cardinal.cantor _

theorem powIter_strictMono (κ : Cardinal.{u}) : StrictMono (powIter κ) :=
  strictMono_nat_of_lt_succ (powIter_lt_succ κ)

/-- Starting from `ℵ₀`, `ℵ₀ < 2^{ℵ₀} < 2^{2^{ℵ₀}} < ...` pairwise strict. -/
theorem aleph0_powIter_strictMono : StrictMono (powIter (ℵ₀ : Cardinal.{u})) :=
  powIter_strictMono (ℵ₀ : Cardinal.{u})

/-! ### Power-set and Russell bounds inside `ZFSet` -/

theorem zf_card_lt_powerset_card (A : ZFSet.{u}) :
    ZFSet.card A < ZFSet.card (ZFSet.powerset A) := by
  rw [ZFSet.card_powerset]
  exact Cardinal.cantor _

/-- `powerset x ∉ x` (proven by strict rank increase under `∈`, hence membership of power set in itself is impossible). -/
theorem powerset_not_mem_self (x : ZFSet.{u}) : ZFSet.powerset x ∉ x := by
  intro h
  have hlt := ZFSet.rank_lt_of_mem h
  rw [ZFSet.rank_powerset] at hlt
  have hls : x.rank < Order.succ x.rank := Order.lt_succ _
  exact lt_irrefl _ (hls.trans hlt)

/-- Separation inside a given `ZFSet` produces the diagonal subset. -/
theorem no_universal_ZFSet : ¬ ∃ U : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∈ U := by
  rintro ⟨U, hU⟩
  let D : ZFSet.{u} := ZFSet.sep (fun y => y ∉ y) U
  have hDU : D ∈ U := hU D
  have hiff : D ∈ D ↔ D ∉ D := by
    constructor
    · intro hd
      exact (ZFSet.mem_sep.mp hd).2
    · intro hnd
      exact ZFSet.mem_sep.mpr ⟨hDU, hnd⟩
  by_cases h : D ∈ D
  · exact (hiff.mp h) h
  · exact h (hiff.mpr h)

/-- For every set there is a set not belonging to it (in particular its power set). -/
theorem exists_not_mem_ZFSet (x : ZFSet.{u}) : ∃ y : ZFSet.{u}, y ∉ x :=
  ⟨ZFSet.powerset x, powerset_not_mem_self x⟩

/-! ### Unboundedness of ordinals and naturals; minimal inductive set -/

theorem no_bounding_ordinal : ¬ ∃ a : Ordinal.{u}, ∀ b : Ordinal.{u}, b ≤ a := by
  rintro ⟨a, ha⟩
  have hle : Order.succ a ≤ a := ha (Order.succ a)
  have hlt : a < Order.succ a := Order.lt_succ a
  exact not_le_of_gt hlt hle

theorem process_unbounded_nat : ∀ n : ℕ, ∃ m : ℕ, n < m :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

/-- No greatest natural number in the `≤` order (negation of `∃ m, ∀ n, n ≤ m`). -/
theorem no_maximal_nat : ¬ ∃ m : ℕ, ∀ n : ℕ, n ≤ m := by
  rintro ⟨m, hm⟩
  have h := hm (m + 1)
  omega

/-- Non-existence of a strict supremum of all naturals; note this follows from irreflexivity alone
and is logically weaker than failure of a maximum (`no_maximal_nat`). -/
theorem no_strict_supremum_nat : ¬ ∃ m : ℕ, ∀ n : ℕ, n < m := by
  rintro ⟨m, hm⟩
  exact Nat.lt_irrefl m (hm m)

/-- Inductive set of natural numbers in von Neumann successor form `n+1` (index version of §4.1). -/
def IsInductiveNat (S : Set ℕ) : Prop :=
  0 ∈ S ∧ ∀ n ∈ S, n + 1 ∈ S

theorem nat_inductive_univ : IsInductiveNat Set.univ :=
  ⟨Set.mem_univ 0, fun n _ => Set.mem_univ (n + 1)⟩

/-- `ℕ` (as `Set.univ`) is the minimal inductive set: every inductive subset contains all naturals. -/
theorem nat_inductive_minimal {S : Set ℕ} (hS : IsInductiveNat S) : S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  induction n with
  | zero => exact hS.1
  | succ n ih => exact hS.2 n ih

/-- No finite inductive subset of `ℕ` exists: finite local recurrence cannot close a finite stage. -/
theorem no_finite_inductive_nat : ¬ ∃ S : Set ℕ, S.Finite ∧ IsInductiveNat S := by
  rintro ⟨S, hfin, hind⟩
  have hSu : S = Set.univ := nat_inductive_minimal hind
  rw [hSu] at hfin
  exact Set.infinite_univ hfin

/-! ### Cantor triangular pairing `π₂(m,n) = (m+n)(m+n+1)/2 + n` -/

def tri (s : ℕ) : ℕ := s * (s + 1) / 2

/-- Paper's exact formula, written via `tri`. -/
def cantorPair (m n : ℕ) : ℕ := tri (m + n) + n

theorem cantorPair_formula (m n : ℕ) :
    cantorPair m n = (m + n) * (m + n + 1) / 2 + n := by
  rw [cantorPair, tri]

theorem two_mul_tri (s : ℕ) : 2 * tri s = s * (s + 1) := by
  have hd : 2 ∣ s * (s + 1) := by
    rcases Nat.even_or_odd s with he | ho
    · obtain ⟨k, hk⟩ := he
      refine ⟨k * (s + 1), ?_⟩
      rw [hk]
      ring
    · obtain ⟨k, hk⟩ := ho
      refine ⟨s * (k + 1), ?_⟩
      rw [hk]
      ring
  have hdm := Nat.div_mul_cancel hd
  unfold tri
  omega

theorem tri_succ (s : ℕ) : tri (s + 1) = tri s + (s + 1) := by
  have h0 := two_mul_tri s
  have h1 := two_mul_tri (s + 1)
  rw [show s * (s + 1) = s * s + s by ring] at h0
  rw [show (s + 1) * (s + 1 + 1) = s * s + (3 * s + 2) by ring] at h1
  omega

theorem tri_strictMono : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro s
  rw [tri_succ]
  omega

theorem tri_ge_self (s : ℕ) : s ≤ tri s := by
  induction s with
  | zero => simp [tri]
  | succ s ih =>
    rw [tri_succ]
    omega

theorem cantorPair_pair_injective {m₁ n₁ m₂ n₂ : ℕ}
    (h : cantorPair m₁ n₁ = cantorPair m₂ n₂) : (m₁, n₁) = (m₂, n₂) := by
  have h' : tri (m₁ + n₁) + n₁ = tri (m₂ + n₂) + n₂ := h
  have hs_eq : m₁ + n₁ = m₂ + n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hT : tri (m₁ + n₁ + 1) ≤ tri (m₂ + n₂) :=
        tri_strictMono.monotone (by omega)
      have hstep := tri_succ (m₁ + n₁)
      omega
    · have hT : tri (m₂ + n₂ + 1) ≤ tri (m₁ + n₁) :=
        tri_strictMono.monotone (by omega)
      have hstep := tri_succ (m₂ + n₂)
      omega
  have hT : tri (m₁ + n₁) = tri (m₂ + n₂) := congrArg tri hs_eq
  rw [hT] at h'
  have hn : n₁ = n₂ := by omega
  have hm : m₁ = m₂ := by omega
  rw [hm, hn]

theorem cantorPair_injective : Function.Injective (fun p : ℕ × ℕ => cantorPair p.1 p.2) := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  exact cantorPair_pair_injective h

theorem cantorPair_surjective : Function.Surjective (fun p : ℕ × ℕ => cantorPair p.1 p.2) := by
  intro N
  have hex : ∃ s : ℕ, N < tri (s + 1) := by
    refine ⟨N, ?_⟩
    have hge := tri_ge_self (N + 1)
    omega
  have hfind : N < tri (Nat.find hex + 1) := Nat.find_spec hex
  by_cases hz : Nat.find hex = 0
  · have hT : tri (Nat.find hex + 1) = tri 1 := by rw [hz]
    have h1 : tri 1 = 1 := by decide
    rw [hT, h1] at hfind
    have hN : N = 0 := by omega
    refine ⟨(0, 0), ?_⟩
    simp [cantorPair, tri, hN]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hmin : ¬ N < tri (k + 1) := Nat.find_min hex (by omega)
    have hfind' : N < tri (k + 1 + 1) := by
      have hh := hfind
      rw [hk] at hh
      exact hh
    have hstep := tri_succ (k + 1)
    refine ⟨((k + 1) - (N - tri (k + 1)), N - tri (k + 1)), ?_⟩
    show tri (((k + 1) - (N - tri (k + 1))) + (N - tri (k + 1))) + (N - tri (k + 1)) = N
    rw [show ((k + 1) - (N - tri (k + 1))) + (N - tri (k + 1)) = k + 1 by omega]
    omega

theorem cantorPair_bijective : Function.Bijective (fun p : ℕ × ℕ => cantorPair p.1 p.2) :=
  ⟨cantorPair_injective, cantorPair_surjective⟩

/-- Cantor pairing equivalence `ℕ × ℕ ≃ ℕ`. -/
noncomputable def cantorPairEquiv : ℕ × ℕ ≃ ℕ :=
  Equiv.ofBijective (fun p : ℕ × ℕ => cantorPair p.1 p.2) cantorPair_bijective

/-- Cardinal consequence: `|ℕ × ℕ| = ℵ₀` (index grid dimension 2, cardinal still `ℵ₀`). -/
theorem mk_nat_prod_eq_aleph0 : Cardinal.mk (ℕ × ℕ) = (ℵ₀ : Cardinal.{0}) := by
  rw [Cardinal.mk_congr cantorPairEquiv, Cardinal.mk_nat]

/-! ### Continuum and independence of Cantor's jump from CH -/

/-- Continuum Hypothesis statement on `Cardinal.{0}` (stated, not assumed). -/
def ContinuumHypothesis : Prop := (2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) = ℵ₁

/-- Continuum cardinality `𝔠` is by definition `2 ^ ℵ₀`. -/
theorem continuum_eq : (𝔠 : Cardinal.{u}) = 2 ^ (ℵ₀ : Cardinal.{u}) := rfl

/-- CH as equality between continuum cardinality and `ℵ₁`. -/
theorem ch_eq_continuum_aleph1 : ContinuumHypothesis ↔ (𝔠 : Cardinal.{0}) = ℵ₁ :=
  Iff.rfl

/-- `ℵ₀ < 2^{ℵ₀}` holds whether or not CH holds. -/
theorem aleph0_lt_continuum : (ℵ₀ : Cardinal.{u}) < 2 ^ (ℵ₀ : Cardinal.{u}) :=
  Cardinal.cantor (ℵ₀ : Cardinal.{u})

/-- `ℵ₀ < ℵ₁` unconditionally (independent of CH). -/
theorem aleph0_lt_aleph1 : (ℵ₀ : Cardinal.{0}) < ℵ₁ := by
  exact Cardinal.aleph0_lt_aleph.mpr (by norm_num)

end SetTheoryCore
