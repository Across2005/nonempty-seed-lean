import QnPeano
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Card

/-!
# Set encodings comparison (§2.1) and `ZFSet.card` / aleph bridges (Task E1/E2)

Covers:
- von Neumann encoding `vEnc` and Zermelo encoding `zEnc` inside `ZFSet`;
- cardinality and rank formulas, pairwise distinctness, `vEnc` union successor vs `zEnc` singleton successor;
- explicit point `zEnc 2 ≠ vEnc 2` while all three sequences admit bijections from `ℕ` (Benacerraf multiple reductions);
- bridge to Mathlib's `ZFSet.card` (`Cardinal`) and to `ℵ₀` for the infinite set `Qset a`.
-/

open Classical Ordinal Cardinal ZFSet

universe u

namespace NonEmptySeed

variable (a : ZFSet.{u})

/-- von Neumann encoding `v_0 = ∅`, `v_{n+1} = v_n ∪ {v_n}`. -/
noncomputable def vEnc : ℕ → ZFSet.{u}
  | 0 => (∅ : ZFSet.{u})
  | n + 1 => vEnc n ∪ ({vEnc n} : ZFSet.{u})

/-- Zermelo encoding `z_0 = ∅`, `z_{n+1} = {z_n}`. -/
noncomputable def zEnc : ℕ → ZFSet.{u}
  | 0 => (∅ : ZFSet.{u})
  | n + 1 => ({zEnc n} : ZFSet.{u})

@[simp] theorem vEnc_zero : vEnc.{u} 0 = (∅ : ZFSet.{u}) := by rw [vEnc]
@[simp] theorem vEnc_succ (n : ℕ) : vEnc.{u} (n + 1) = vEnc.{u} n ∪ ({vEnc.{u} n} : ZFSet.{u}) := by rw [vEnc]
@[simp] theorem zEnc_zero : zEnc.{u} 0 = (∅ : ZFSet.{u}) := by rw [zEnc]
@[simp] theorem zEnc_succ (n : ℕ) : zEnc.{u} (n + 1) = ({zEnc.{u} n} : ZFSet.{u}) := by rw [zEnc]

theorem coe_vEnc_insert (n : ℕ) :
    (↑(vEnc.{u} (n + 1)) : Set ZFSet.{u}) = insert (vEnc.{u} n) (↑(vEnc.{u} n) : Set ZFSet.{u}) := by
  rw [vEnc_succ, ← Set.union_singleton]
  ext z
  simp

theorem vEnc_not_mem_coe (n : ℕ) : vEnc.{u} n ∉ (↑(vEnc.{u} n) : Set ZFSet.{u}) :=
  ZFSet.mem_irrefl (vEnc.{u} n)

theorem vEnc_finite_and_ncard (n : ℕ) :
    (↑(vEnc.{u} n) : Set ZFSet.{u}).Finite ∧ (↑(vEnc.{u} n) : Set ZFSet.{u}).ncard = n := by
  induction n with
  | zero =>
    constructor
    · simp
    · simp
  | succ n ih =>
    obtain ⟨hfin, hnc⟩ := ih
    rw [coe_vEnc_insert]
    constructor
    · exact hfin.insert _
    · rw [Set.ncard_insert_of_notMem (vEnc_not_mem_coe n) hfin, hnc]

theorem ncard_vEnc (n : ℕ) : (↑(vEnc.{u} n) : Set ZFSet.{u}).ncard = n :=
  (vEnc_finite_and_ncard n).2

theorem ncard_zEnc_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (↑(zEnc.{u} n) : Set ZFSet.{u}).ncard = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [zEnc_succ]
  simp

theorem rank_zEnc (n : ℕ) : (zEnc.{u} n).rank = (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zEnc_succ, ZFSet.rank_singleton, Order.succ_eq_add_one, ih, ← Nat.cast_add_one]

theorem zEnc_injective : Function.Injective (zEnc.{u}) := by
  intro m n h
  have hr := congrArg ZFSet.rank h
  rw [rank_zEnc, rank_zEnc] at hr
  exact Nat.cast_inj.mp hr

theorem vEnc_injective : Function.Injective (vEnc.{u}) := by
  intro m n h
  have hnc := congrArg (fun x : ZFSet.{u} => (↑x : Set ZFSet.{u}).ncard) h
  rw [ncard_vEnc, ncard_vEnc] at hnc
  exact hnc

/-- Explicit point where the two classical encodings differ as sets, despite being isomorphic as Peano structures. -/
theorem zEnc_two_ne_vEnc_two : (zEnc.{u} 2) ≠ (vEnc.{u} 2) := by
  intro h
  have hnc := congrArg (fun x : ZFSet.{u} => (↑x : Set ZFSet.{u}).ncard) h
  rw [ncard_vEnc, ncard_zEnc_of_pos (by norm_num : 1 ≤ 2)] at hnc
  norm_num at hnc

abbrev ZType := {q : ZFSet.{u} // q ∈ Set.range (zEnc.{u})}
abbrev VType := {q : ZFSet.{u} // q ∈ Set.range (vEnc.{u})}

/-- All three sequences give types isomorphic to `ℕ` (three different set encodings, one structure). -/
theorem benacerraf_three_encodings_isomorphic (a : ZFSet.{u}) :
    Nonempty (ℕ ≃ ZType.{u}) ∧ Nonempty (ℕ ≃ VType.{u}) ∧ Nonempty (ℕ ≃ QType a) := by
  constructor
  · refine ⟨Equiv.ofBijective (fun n : ℕ => (⟨zEnc.{u} n, ⟨n, rfl⟩⟩ : ZType.{u})) ⟨?_, ?_⟩⟩
    · intro m n h
      exact zEnc_injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, Subtype.ext hn⟩
  constructor
  · refine ⟨Equiv.ofBijective (fun n : ℕ => (⟨vEnc.{u} n, ⟨n, rfl⟩⟩ : VType.{u})) ⟨?_, ?_⟩⟩
    · intro m n h
      exact vEnc_injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, Subtype.ext hn⟩
  · exact ⟨peanoEquiv a⟩

/-- Element-wise non-membership self fact for `a` in `Q_0`. -/
theorem a_mem_Qseq_zero : a ∈ Qseq a 0 := by
  rw [Qseq_zero]
  exact ZFSet.mem_singleton.mpr rfl

/-- Explicit bijection between `Fin n` and the elements of `Q_n` for `n ≥ 1`. -/
noncomputable def finEquivQseqSubtype {n : ℕ} (hn : 1 ≤ n) :
    Fin n ≃ {q : ZFSet.{u} // q ∈ Qseq a n} := by
  refine Equiv.ofBijective (fun k : Fin n => (⟨Qseq a k.val, Qseq_mem_self_of_lt a k.isLt⟩ :
    {q : ZFSet.{u} // q ∈ Qseq a n})) ⟨?_, ?_⟩
  · intro i j hij
    exact Fin.ext (Qseq_injective a (congrArg Subtype.val hij))
  · intro q
    have hq : (q : ZFSet.{u}) ∈ Qseq a n := q.property
    obtain ⟨k, hk, hkx⟩ := (mem_Qseq_of_pos_iff a hn).mp hq
    exact ⟨⟨k, hk⟩, Subtype.ext hkx⟩

/-- Explicit bijection between `Fin 1` and the single element of `Q_0`. -/
noncomputable def unitFinEquivQseqZero : Fin 1 ≃ {q : ZFSet.{u} // q ∈ Qseq a 0} := by
  refine Equiv.ofBijective (fun _ : Fin 1 => (⟨a, a_mem_Qseq_zero a⟩ :
    {q : ZFSet.{u} // q ∈ Qseq a 0})) ⟨?_, ?_⟩
  · intro i j _
    exact Subsingleton.elim i j
  · intro q
    refine ⟨0, Subtype.ext ?_⟩
    have hq : (q : ZFSet.{u}) ∈ Qseq a 0 := q.property
    have hmem : (q : ZFSet.{u}) ∈ ({a} : ZFSet.{u}) := by
      rw [← Qseq_zero]
      exact hq
    exact (ZFSet.mem_singleton.mp hmem).symm

/-- E1: `ZFSet.card` of `Q_0` is 1. -/
theorem zf_card_Qseq_zero : ZFSet.card (Qseq a 0) = (1 : Cardinal.{u}) := by
  rw [Qseq_zero]
  exact ZFSet.card_singleton

/-- E1: `ZFSet.card` of `Q_n` for `n ≥ 1` is `n`. -/
theorem zf_card_Qseq_pos {n : ℕ} (hn : 1 ≤ n) :
    ZFSet.card (Qseq a n) = (n : Cardinal.{u}) := by
  have hmk : Cardinal.mk {q : ZFSet.{u} // q ∈ Qseq a n} = (n : Cardinal.{u + 1}) := by
    rw [Cardinal.mk_eq_nat_iff]
    exact ⟨(finEquivQseqSubtype a hn).symm⟩
  have hlink := ZFSet.cardinalMk_coe_sort (x := Qseq a n)
  rw [hmk] at hlink
  have hlift : Cardinal.lift.{u + 1} (n : Cardinal.{u}) = ((n : ℕ) : Cardinal.{u + 1}) :=
    Cardinal.lift_natCast n
  rw [← hlift] at hlink
  exact Cardinal.lift_inj.mp hlink.symm

/-- Explicit bijection `ℕ` to members of `Qset a` (for `Countable` and `Infinite` instance transport). -/
noncomputable def natEquivQsetMembers : ℕ ≃ {q : ZFSet.{u} // q ∈ Qset a} := by
  refine Equiv.ofBijective (fun n : ℕ => (⟨Qseq a n, (mem_Qset_iff a).mpr ⟨n, rfl⟩⟩ :
    {q : ZFSet.{u} // q ∈ Qset a})) ⟨?_, ?_⟩
  · intro m n h
    exact Qseq_injective a (congrArg Subtype.val h)
  · intro q
    have hq : (q : ZFSet.{u}) ∈ Qset a := q.property
    obtain ⟨n, hn⟩ := (mem_Qset_iff a).mp hq
    exact ⟨n, Subtype.ext hn⟩

/-- E1: `Qset a` has ZFC cardinality `ℵ₀` in `ZFSet.card`. -/
theorem zf_card_Qset_aleph0 : ZFSet.card (Qset a) = (ℵ₀ : Cardinal.{u}) := by
  have hmk : Cardinal.mk {q : ZFSet.{u} // q ∈ Qset a} = (ℵ₀ : Cardinal.{u + 1}) := by
    let e := natEquivQsetMembers a
    have : Countable {q : ZFSet.{u} // q ∈ Qset a} :=
      Function.Injective.countable (f := fun q : {q : ZFSet.{u} // q ∈ Qset a} => e.symm q)
        e.symm.injective
    have : Infinite {q : ZFSet.{u} // q ∈ Qset a} :=
      Infinite.of_injective (fun n : ℕ => e n) e.injective
    exact Cardinal.mk_eq_aleph0 _
  have hlink := ZFSet.cardinalMk_coe_sort (x := Qset a)
  rw [hmk] at hlink
  have hlift : Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{u}) = (ℵ₀ : Cardinal.{u + 1}) :=
    Cardinal.lift_aleph0
  rw [← hlift] at hlink
  exact Cardinal.lift_inj.mp hlink.symm

end NonEmptySeed
