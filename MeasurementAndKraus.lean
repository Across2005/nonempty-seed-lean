import PhysicsAlgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Measurement, Lüders updates, Kraus channels, loss statistics, Jaynes–Cummings, decoherence

Formalizes the algebraic/analytic identities of Section 3.2–3.5 of the paper without modifying
standard quantum mechanics. Born's rule and collapse selection are quantum postulates, not
theorems proved here; likewise complete positivity is cited via Stinespring/Kraus and is not
re-proven from operator-space foundations here.

1. General Kraus family `{K_k}`: trace preservation, unit trace of `ρ_k` for `p_k ≠ 0`,
   `∑ p_k = Tr ρ`, and weighted-average reconstruction `∑ p_k ρ_k = E(ρ)` when all `p_k ≠ 0`.
2. Lüders non-selective update: trace preservation and sector probability invariance.
3. Qubit Proposition 3.1: `α ≠ 0, β ≠ 0` implies `α|0⟩ + β|1⟩` is not a number eigenvector;
   `|0⟩` and `|1⟩` are eigenvectors with eigenvalues `0` and `1`; pure density matrix has trace 1.
4. Loss channel binomial combinatorics (Proposition 3.2): factorial-ratio equals `choose`,
   binomial probabilities sum to 1 and are nonnegative for `0 ≤ T ≤ 1`; operator-level action and
   basis completeness on algebraic Fock space `ℕ →₀ ℂ` for `K_m = T^{N/2} c^m` (the order in eq. `loss_kraus`),
   plus a formal counterexample showing the reversed order `c^m T^{N/2}` gives sum `3/4 ≠ 1` at `T = 1/2` on `|1⟩`.
5. Jaynes–Cummings (eqs. 41–43): exact `P_exc` dimensionless conversion, envelope bound and attainment,
   resonance form and first maximum/return times, `1, 1/2, 1/26` envelopes, and `p_0` threshold.
6. Decoherence cross-term bound `‖α * conj β * r‖ ≤ ‖α‖ * ‖β‖` from `‖r‖ ≤ 1`.
-/

open scoped Classical Matrix

noncomputable section

namespace MeasurementKraus

section KrausGeneral

/-- Non-selective Kraus channel `E(ρ) = ∑_{k∈s} K_k ρ K_kᴴ`. -/
def krausChannel {n ι : Type*} [Fintype n] (s : Finset ι) (K : ι → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ k ∈ s, K k * ρ * (K k)ᴴ

/-- Outcome probability (Born weight) `p_k = Tr(K_k ρ K_kᴴ)`. -/
def krausProb {n ι : Type*} [Fintype n] (K : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) (k : ι) : ℂ :=
  Matrix.trace (K k * ρ * (K k)ᴴ)

/-- Selective conditional state `ρ_k = p_k⁻¹ • (K_k ρ K_kᴴ)`. -/
def krausSelectiveState {n ι : Type*} [Fintype n] (K : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) (k : ι) :
    Matrix n n ℂ :=
  (krausProb K ρ k)⁻¹ • (K k * ρ * (K k)ᴴ)

theorem trace_krausChannel {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (K : ι → Matrix n n ℂ) (hK : ∑ k ∈ s, (K k)ᴴ * K k = 1) (ρ : Matrix n n ℂ) :
    Matrix.trace (krausChannel s K ρ) = Matrix.trace ρ := by
  calc Matrix.trace (krausChannel s K ρ)
      = ∑ k ∈ s, Matrix.trace (K k * ρ * (K k)ᴴ) := by
        rw [krausChannel, Matrix.trace_sum]
    _ = ∑ k ∈ s, Matrix.trace ((K k)ᴴ * K k * ρ) := by
        apply Finset.sum_congr rfl
        intro k _
        exact Matrix.trace_mul_cycle (K k) ρ (K k)ᴴ
    _ = Matrix.trace ((∑ k ∈ s, (K k)ᴴ * K k) * ρ) := by
        rw [Matrix.sum_mul, ← Matrix.trace_sum]
    _ = Matrix.trace ρ := by rw [hK, Matrix.one_mul]

theorem sum_krausProb_eq_trace {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (K : ι → Matrix n n ℂ) (hK : ∑ k ∈ s, (K k)ᴴ * K k = 1) (ρ : Matrix n n ℂ) :
    ∑ k ∈ s, krausProb K ρ k = Matrix.trace ρ := by
  have h := trace_krausChannel s K hK ρ
  rw [krausChannel, Matrix.trace_sum] at h
  exact h

theorem trace_krausSelectiveState {n ι : Type*} [Fintype n] (K : ι → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} {k : ι} (hp : krausProb K ρ k ≠ 0) :
    Matrix.trace (krausSelectiveState K ρ k) = 1 := by
  rw [krausSelectiveState, Matrix.trace_smul, smul_eq_mul]
  exact inv_mul_cancel₀ hp

/-- `∑ p_k ρ_k = E(ρ)` when all outcome probabilities are nonzero. -/
theorem kraus_weighted_average_eq_channel {n ι : Type*} [Fintype n]
    (s : Finset ι) (K : ι → Matrix n n ℂ) {ρ : Matrix n n ℂ}
    (hp : ∀ k ∈ s, krausProb K ρ k ≠ 0) :
    (∑ k ∈ s, krausProb K ρ k • krausSelectiveState K ρ k) = krausChannel s K ρ := by
  rw [krausChannel]
  apply Finset.sum_congr rfl
  intro k hk
  rw [krausSelectiveState, smul_smul, mul_inv_cancel₀ (hp k hk), one_smul]

end KrausGeneral

section Luders

/-- Lüders non-selective update `E_L(ρ) = ∑_{k∈s} P_k ρ P_k`. -/
def ludersMap {n ι : Type*} [Fintype n] (s : Finset ι) (P : ι → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ k ∈ s, P k * ρ * P k

theorem trace_proj_cycle_idem {n : Type*} [Fintype n] {P ρ : Matrix n n ℂ} (hIdem : P * P = P) :
    Matrix.trace (P * ρ * P) = Matrix.trace (P * ρ) := by
  rw [Matrix.trace_mul_comm (P * ρ) P, ← Matrix.mul_assoc, hIdem]

theorem trace_ludersMap {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (P : ι → Matrix n n ℂ)
    (hIdem : ∀ k ∈ s, P k * P k = P k) (hSum : ∑ k ∈ s, P k = 1) (ρ : Matrix n n ℂ) :
    Matrix.trace (ludersMap s P ρ) = Matrix.trace ρ := by
  calc Matrix.trace (ludersMap s P ρ)
      = ∑ k ∈ s, Matrix.trace (P k * ρ * P k) := by
        rw [ludersMap, Matrix.trace_sum]
    _ = ∑ k ∈ s, Matrix.trace (P k * P k * ρ) := by
        apply Finset.sum_congr rfl
        intro k _
        exact Matrix.trace_mul_cycle (P k) ρ (P k)
    _ = ∑ k ∈ s, Matrix.trace (P k * ρ) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hIdem k hk]
    _ = Matrix.trace ((∑ k ∈ s, P k) * ρ) := by
        rw [Matrix.sum_mul, ← Matrix.trace_sum]
    _ = Matrix.trace ρ := by rw [hSum, Matrix.one_mul]

/-- Sector probability invariance under non-selective Lüders update:
`Tr(P_m E_L(ρ)) = Tr(P_m ρ)` for mutually orthogonal idempotents in the family. -/
theorem luders_sector_prob_invariant {n ι : Type*} [Fintype n]
    (s : Finset ι) (P : ι → Matrix n n ℂ)
    (hIdem : ∀ k ∈ s, P k * P k = P k)
    (hOrth : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → P k * P l = 0)
    {m : ι} (hm : m ∈ s) {ρ : Matrix n n ℂ} :
    Matrix.trace (P m * ludersMap s P ρ) = Matrix.trace (P m * ρ) := by
  calc Matrix.trace (P m * ludersMap s P ρ)
      = ∑ k ∈ s, Matrix.trace (P m * (P k * ρ * P k)) := by
        rw [ludersMap, Matrix.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace (P m * (P m * ρ * P m)) := by
        apply Finset.sum_eq_single m
        · intro b hb hbm
          have hzero : P m * (P b * ρ * P b) = 0 := by
            calc P m * (P b * ρ * P b) = (P m * P b) * ρ * P b := by
                  simp only [← Matrix.mul_assoc]
              _ = 0 := by rw [hOrth m hm b hb hbm.symm, Matrix.zero_mul, Matrix.zero_mul]
          rw [hzero, Matrix.trace_zero]
        · intro hnot
          exact absurd hm hnot
    _ = Matrix.trace (P m * ρ * P m) := by
        congr 1
        calc P m * (P m * ρ * P m) = (P m * P m) * ρ * P m := by
              simp only [← Matrix.mul_assoc]
          _ = P m * ρ * P m := by rw [hIdem m hm]
    _ = Matrix.trace (P m * ρ) := trace_proj_cycle_idem (hIdem m hm)

/-- Selective Lüders update for outcome `m` with nonzero sector probability has unit trace. -/
theorem trace_ludersSelective {n ι : Type*} [Fintype n]
    (s : Finset ι) (P : ι → Matrix n n ℂ) {m : ι} (hm : m ∈ s)
    (hIdem : ∀ k ∈ s, P k * P k = P k)
    {ρ : Matrix n n ℂ} (hp : Matrix.trace (P m * ρ) ≠ 0) :
    Matrix.trace ((Matrix.trace (P m * ρ * P m))⁻¹ • (P m * ρ * P m)) = 1 := by
  rw [Matrix.trace_smul, smul_eq_mul, trace_proj_cycle_idem (hIdem m hm), inv_mul_cancel₀ hp]

end Luders

section Qubit

/-- Two-dimensional number operator `diag(0, 1)` on `span{|0⟩, |1⟩}`. -/
def N2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, 1]]

def P0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]

def P1 : Matrix (Fin 2) (Fin 2) ℂ := N2

theorem P0_mul_P1 : P0 * P1 = 0 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [P0, P1, N2, Matrix.mul_apply, Fin.sum_univ_two]

theorem P1_mul_P0 : P1 * P0 = 0 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [P0, P1, N2, Matrix.mul_apply, Fin.sum_univ_two]

set_option linter.unusedSimpArgs false in
theorem P0_add_P1 : P0 + P1 = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [P0, P1, N2, Matrix.one_apply]

theorem P0_idem : P0 * P0 = P0 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [P0, Matrix.mul_apply, Fin.sum_univ_two]

theorem P1_idem : P1 * P1 = P1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [P1, N2, Matrix.mul_apply, Fin.sum_univ_two]

/-- `|0⟩` is an eigenvector of `N` with eigenvalue `0`. -/
theorem N2_eigen_zero :
    N2.mulVec (![1, 0] : Fin 2 → ℂ) = (0 : ℂ) • (![1, 0] : Fin 2 → ℂ) := by
  funext i
  fin_cases i <;> simp [N2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `|1⟩` is an eigenvector of `N` with eigenvalue `1`. -/
theorem N2_eigen_one :
    N2.mulVec (![0, 1] : Fin 2 → ℂ) = (1 : ℂ) • (![0, 1] : Fin 2 → ℂ) := by
  funext i
  fin_cases i <;> simp [N2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Proposition 3.1 (number-eigenstate criterion): if `α ≠ 0` and `β ≠ 0`,
then `α|0⟩ + β|1⟩` is not an eigenvector of `N = diag(0,1)`. -/
theorem prop_3_1_not_number_eigenvector {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ ∃ lam : ℂ, N2.mulVec ![α, β] = lam • (![α, β] : Fin 2 → ℂ) := by
  rintro ⟨lam, hlam⟩
  have h0 := congrFun hlam 0
  have h1 := congrFun hlam 1
  have h0' : (0 : ℂ) = lam * α := by
    simpa [N2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have h1' : β = lam * β := by
    simpa [N2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hlam1 : lam = 1 := by
    apply mul_right_cancel₀ hβ
    rw [one_mul]
    exact h1'.symm
  rw [hlam1, one_mul] at h0'
  exact hα h0'.symm

/-- Pure qubit density matrix `|ψ⟩⟨ψ|` for `|ψ⟩ = α|0⟩ + β|1⟩`. -/
def qubitDensity (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![α * (starRingEnd ℂ) α, α * (starRingEnd ℂ) β], ![β * (starRingEnd ℂ) α, β * (starRingEnd ℂ) β]]

theorem trace_qubitDensity {α β : ℂ} (h : Complex.normSq α + Complex.normSq β = 1) :
    Matrix.trace (qubitDensity α β) = 1 := by
  have ht : Matrix.trace (qubitDensity α β) =
      α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β := by
    simp [qubitDensity, Matrix.trace, Fin.sum_univ_two]
  rw [ht, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, h, Complex.ofReal_one]

end Qubit

section LossKraus

/-- Scalar binomial identity behind Proposition 3.2. -/
theorem descFactorial_ratio_eq_choose {n m : ℕ} (hm : m ≤ n) :
    ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) / (m.factorial : ℝ) = (n.choose m : ℝ) := by
  have hR : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hm1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm2 : ((n - m).factorial : ℝ) ≠ 0 := by positivity
  rw [div_div, div_eq_iff (mul_ne_zero hm2 hm1)]
  linear_combination -hR

/-- Diagonal scalar factor `⟨n|K_mᴴ K_m|n⟩` from eq. (37) before inserting the square root factors. -/
def lossWeight (n m : ℕ) (T : ℝ) : ℝ :=
  (1 - T) ^ m / (m.factorial : ℝ) * (T ^ (n - m) * ((n.factorial : ℝ) / ((n - m).factorial : ℝ)))

theorem lossWeight_eq_binomial {n m : ℕ} (hm : m ≤ n) (T : ℝ) :
    lossWeight n m T = (n.choose m : ℝ) * (1 - T) ^ m * T ^ (n - m) := by
  have hreorder : lossWeight n m T =
      (((n.factorial : ℝ) / ((n - m).factorial : ℝ)) / (m.factorial : ℝ)) *
        ((1 - T) ^ m * T ^ (n - m)) := by
    rw [lossWeight]
    ring
  rw [hreorder, descFactorial_ratio_eq_choose hm]
  ring

theorem loss_binomial_nonneg {n m : ℕ} {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    0 ≤ (n.choose m : ℝ) * (1 - T) ^ m * T ^ (n - m) := by
  have h1T : 0 ≤ 1 - T := by linarith
  positivity

theorem loss_binomial_sum_one (n : ℕ) (T : ℝ) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (1 - T) ^ m * T ^ (n - m) = 1 := by
  calc ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (1 - T) ^ m * T ^ (n - m)
      = ∑ m ∈ Finset.range (n + 1), (1 - T) ^ m * T ^ (n - m) * (n.choose m : ℝ) := by
        apply Finset.sum_congr rfl
        intro m _
        ring
    _ = ((1 - T) + T) ^ n := (add_pow (1 - T) T n).symm
    _ = 1 := by norm_num

end LossKraus

section JaynesCummings

/-- Original-parameter excitation probability, eq. (41). -/
def PexcOriginal (Δ g t : ℝ) : ℝ :=
  (4 * g ^ 2 / (Δ ^ 2 + 4 * g ^ 2)) * (Real.sin (Real.sqrt (Δ ^ 2 + 4 * g ^ 2) / 2 * t)) ^ 2

/-- Dimensionless excitation probability `P_exc(τ; δ)`, eq. (42). -/
def PexcDimless (δ τ : ℝ) : ℝ :=
  (4 / (4 + δ ^ 2)) * (Real.sin (Real.sqrt (4 + δ ^ 2) / 2 * τ)) ^ 2

theorem four_add_sq_pos (δ : ℝ) : 0 < 4 + δ ^ 2 := by
  nlinarith [sq_nonneg δ]

theorem PexcOriginal_eq_dimless (Δ g t : ℝ) (hg : 0 < g) :
    PexcOriginal Δ g t = PexcDimless (Δ / g) (g * t) := by
  rw [PexcOriginal, PexcDimless]
  have hg0 : g ≠ 0 := ne_of_gt hg
  have hden1 : (0 : ℝ) < Δ ^ 2 + 4 * g ^ 2 := by
    have hg2 : (0 : ℝ) < g ^ 2 := by positivity
    nlinarith [sq_nonneg Δ]
  have hden2 : (0 : ℝ) < 4 + (Δ / g) ^ 2 := four_add_sq_pos _
  have hcoef : 4 * g ^ 2 / (Δ ^ 2 + 4 * g ^ 2) = 4 / (4 + (Δ / g) ^ 2) := by
    field_simp [ne_of_gt hden1, ne_of_gt hden2]
    ring
  have hunder : Δ ^ 2 + 4 * g ^ 2 = g ^ 2 * (4 + (Δ / g) ^ 2) := by
    field_simp [hg0]
    ring
  have hphase : Real.sqrt (Δ ^ 2 + 4 * g ^ 2) / 2 * t =
      Real.sqrt (4 + (Δ / g) ^ 2) / 2 * (g * t) := by
    rw [hunder, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq (le_of_lt hg)]
    ring
  rw [hcoef, hphase]

theorem PexcDimless_nonneg (δ τ : ℝ) : 0 ≤ PexcDimless δ τ := by
  rw [PexcDimless]
  apply mul_nonneg
  · exact div_nonneg (by norm_num) (le_of_lt (four_add_sq_pos δ))
  · exact sq_nonneg _

/-- Global envelope upper bound `P_exc ≤ P_max(δ) = 4/(4+δ²)`. -/
theorem PexcDimless_le_envelope (δ τ : ℝ) :
    PexcDimless δ τ ≤ 4 / (4 + δ ^ 2) := by
  have hc : 0 ≤ 4 / (4 + δ ^ 2) :=
    div_nonneg (by norm_num) (le_of_lt (four_add_sq_pos δ))
  have hs : Real.sin (Real.sqrt (4 + δ ^ 2) / 2 * τ) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt (4 + δ ^ 2) / 2 * τ),
      sq_nonneg (Real.cos (Real.sqrt (4 + δ ^ 2) / 2 * τ))]
  calc PexcDimless δ τ ≤ 4 / (4 + δ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hs hc
    _ = 4 / (4 + δ ^ 2) := mul_one _

/-- The envelope is exactly attained at `τ_* = π / √(4+δ²)` (so the supremum bound is tight). -/
theorem PexcDimless_attains_envelope (δ : ℝ) :
    PexcDimless δ (Real.pi / Real.sqrt (4 + δ ^ 2)) = 4 / (4 + δ ^ 2) := by
  have hsq : (0 : ℝ) < Real.sqrt (4 + δ ^ 2) := Real.sqrt_pos.mpr (four_add_sq_pos δ)
  have harg : Real.sqrt (4 + δ ^ 2) / 2 * (Real.pi / Real.sqrt (4 + δ ^ 2)) = Real.pi / 2 := by
    field_simp [ne_of_gt hsq]
  rw [PexcDimless, harg, Real.sin_pi_div_two, one_pow, mul_one]

theorem envelope_val_delta_zero : (4 / (4 + (0 : ℝ) ^ 2)) = 1 := by norm_num

theorem envelope_val_delta_two : (4 / (4 + (2 : ℝ) ^ 2)) = 1 / 2 := by norm_num

theorem envelope_val_delta_ten : (4 / (4 + (10 : ℝ) ^ 2)) = 1 / 26 := by norm_num

/-- Resonance `Δ = 0`: `P_exc(t) = sin²(gt)`. -/
theorem PexcOriginal_resonant (g t : ℝ) (hg : 0 < g) :
    PexcOriginal 0 g t = (Real.sin (g * t)) ^ 2 := by
  rw [PexcOriginal]
  have hg0 : g ≠ 0 := ne_of_gt hg
  have hden : (4 : ℝ) * g ^ 2 ≠ 0 := by positivity
  have hcoef : 4 * g ^ 2 / (0 ^ 2 + 4 * g ^ 2) = 1 := by
    rw [zero_pow (by norm_num : 2 ≠ 0), zero_add]
    exact div_self hden
  have harg : Real.sqrt (0 ^ 2 + 4 * g ^ 2) / 2 * t = g * t := by
    rw [zero_pow (by norm_num : 2 ≠ 0), zero_add,
      show (4 : ℝ) * g ^ 2 = (2 * g) ^ 2 by ring,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * g)]
    ring
  rw [hcoef, harg, one_mul]

/-- First resonant maximum at `t_* = π/(2g)`. -/
theorem PexcOriginal_resonant_first_max {g : ℝ} (hg : 0 < g) :
    PexcOriginal 0 g (Real.pi / (2 * g)) = 1 := by
  rw [PexcOriginal_resonant g _ hg]
  have hg0 : g ≠ 0 := ne_of_gt hg
  have harg : g * (Real.pi / (2 * g)) = Real.pi / 2 := by
    field_simp [hg0]
  rw [harg, Real.sin_pi_div_two, one_pow]

/-- Recurrence: resonant probability returns to zero at `t = kπ/g` for every natural `k`. -/
theorem PexcOriginal_resonant_return_zero {g : ℝ} (hg : 0 < g) (k : ℕ) :
    PexcOriginal 0 g ((k : ℝ) * Real.pi / g) = 0 := by
  rw [PexcOriginal_resonant g _ hg]
  have hg0 : g ≠ 0 := ne_of_gt hg
  have harg : g * ((k : ℝ) * Real.pi / g) = (k : ℝ) * Real.pi := by
    field_simp [hg0]
  rw [harg, Real.sin_nat_mul_pi, zero_pow (by norm_num : 2 ≠ 0)]

private theorem abs_le_iff_sq_le_of_nonneg {δ R : ℝ} (hR : 0 ≤ R) :
    |δ| ≤ R ↔ δ ^ 2 ≤ R ^ 2 := by
  constructor
  · intro h
    have h1 := abs_le.mp h
    nlinarith [sq_nonneg δ]
  · intro h
    rw [← sq_abs δ] at h
    nlinarith [abs_nonneg δ]

/-- General threshold condition, eq. (43): for `0 < p_0 < 1`,
`4/(4+δ²) ≥ p_0` if and only if `|δ| ≤ √(4(1-p_0)/p_0)`. -/
theorem jc_threshold_iff {p₀ δ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    p₀ ≤ 4 / (4 + δ ^ 2) ↔ |δ| ≤ Real.sqrt (4 * (1 - p₀) / p₀) := by
  have hden : 0 < 4 + δ ^ 2 := four_add_sq_pos δ
  have hratio : 0 ≤ 4 * (1 - p₀) / p₀ := by
    apply div_nonneg
    · nlinarith
    · exact le_of_lt hp0
  have hR0 : 0 ≤ Real.sqrt (4 * (1 - p₀) / p₀) := Real.sqrt_nonneg _
  have hRsq : (Real.sqrt (4 * (1 - p₀) / p₀)) ^ 2 = 4 * (1 - p₀) / p₀ := Real.sq_sqrt hratio
  rw [abs_le_iff_sq_le_of_nonneg hR0, hRsq, le_div_iff₀ hden, le_div_iff₀ hp0]
  constructor <;> intro h <;> nlinarith

/-- Special threshold `p_0 = 9/10`: `9/10 ≤ 4/(4+δ²)` iff `|δ| ≤ 2/3`. -/
theorem jc_threshold_nine_tenths (δ : ℝ) :
    (9 / 10 : ℝ) ≤ 4 / (4 + δ ^ 2) ↔ |δ| ≤ 2 / 3 := by
  have hden : 0 < 4 + δ ^ 2 := four_add_sq_pos δ
  rw [le_div_iff₀ hden, abs_le]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    nlinarith

end JaynesCummings

section Decoherence

/-- Cross-term suppression bound from `|r(t)| ≤ 1`: `|α \bar β r(t)| ≤ |α||β|`. -/
theorem decoherence_cross_term_bound {α β r : ℂ} (hr : ‖r‖ ≤ 1) :
    ‖α * (starRingEnd ℂ) β * r‖ ≤ ‖α‖ * ‖β‖ := by
  have hconj : ‖(starRingEnd ℂ) β‖ = ‖β‖ := by simp
  rw [norm_mul, norm_mul, hconj]
  have hab : 0 ≤ ‖α‖ * ‖β‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ‖α‖ * ‖β‖ * ‖r‖ ≤ ‖α‖ * ‖β‖ * 1 :=
        mul_le_mul_of_nonneg_left hr hab
    _ = ‖α‖ * ‖β‖ := mul_one _

end Decoherence


section LossKrausOperatorLevel

open PhysicsAlgebra

noncomputable def innerFock (u v : ℕ →₀ ℂ) : ℂ :=
  u.sum fun i a => (starRingEnd ℂ a) * v i

theorem innerFock_ket_left (m : ℕ) (v : ℕ →₀ ℂ) : innerFock (ket m) v = v m := by
  simp [innerFock, ket]

theorem innerFock_smul_smul_ket (c d : ℂ) (m n : ℕ) :
    innerFock (c • ket m) (d • ket n) = (starRingEnd ℂ c) * d * (if m = n then (1 : ℂ) else 0) := by
  classical
  by_cases h : m = n
  · subst h
    simp [innerFock, ket]
  · simp [innerFock, ket, h]

theorem innerFock_self_smul_ket (c : ℂ) (m : ℕ) :
    innerFock (c • ket m) (c • ket m) = starRingEnd ℂ c * c := by
  rw [innerFock_smul_smul_ket]
  simp

noncomputable def tScale (T : ℝ) : BFock →ₗ[ℂ] BFock :=
  Finsupp.linearCombination ℂ (fun n => (Real.sqrt (T ^ n) : ℂ) • ket n)

theorem tScale_ket (T : ℝ) (n : ℕ) : tScale T (ket n) = (Real.sqrt (T ^ n) : ℂ) • ket n := by
  simp [tScale, ket]

theorem annOp_pow_ket {m n : ℕ} (hm : m ≤ n) :
    (annOp ^ m) (ket n) =
      (Real.sqrt ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) : ℂ) • ket (n - m) := by
  induction m generalizing n with
  | zero =>
      have h1 : ((n.factorial : ℝ) / (((n - 0 : ℕ)).factorial : ℝ)) = 1 := by
        rw [Nat.sub_zero]
        exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      rw [h1, Real.sqrt_one, Complex.ofReal_one, one_smul]
      simp
  | succ m ih =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hmk : m ≤ k := by omega
      have hidx : (k + 1) - (m + 1) = k - m := by omega
      rw [hidx]
      change (annOp ^ m) (annOp (ket (k + 1))) = _
      rw [annOp_ket_succ, map_smul, ih hmk, smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [Nat.factorial_succ k]
      push_cast
      ring

theorem annOp_pow_ket_of_lt {m n : ℕ} (hmn : n < m) :
    (annOp ^ m) (ket n) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
      change (annOp ^ m) (annOp (ket n)) = 0
      cases n with
      | zero => rw [annOp_ket_zero, map_zero]
      | succ k =>
          rw [annOp_ket_succ, map_smul, ih (by omega), smul_zero]

noncomputable def lossPref (m : ℕ) (T : ℝ) : ℝ :=
  Real.sqrt ((1 - T) ^ m / (m.factorial : ℝ))

noncomputable def lossKrausCorrect (T : ℝ) (m : ℕ) : BFock →ₗ[ℂ] BFock :=
  (lossPref m T : ℂ) • (tScale T ∘ₗ (annOp ^ m))

noncomputable def lossKrausReversed (T : ℝ) (m : ℕ) : BFock →ₗ[ℂ] BFock :=
  (lossPref m T : ℂ) • ((annOp ^ m) ∘ₗ tScale T)

theorem lossKrausCorrect_action {n m : ℕ} (hm : m ≤ n) (_hT : 0 ≤ T) (hT1 : T ≤ 1) :
    lossKrausCorrect T m (ket n) =
      (Real.sqrt ((n.choose m : ℝ) * (1 - T) ^ m * T ^ (n - m)) : ℂ) • ket (n - m) := by
  have h1T : 0 ≤ 1 - T := by linarith
  simp only [lossKrausCorrect, lossPref, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [annOp_pow_ket hm, map_smul, tScale_ket]
  simp only [smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (by positivity) : (0:ℝ) ≤ (n.factorial : ℝ) / ((n - m).factorial : ℝ)) (T ^ (n - m))]
  rw [← Real.sqrt_mul (div_nonneg (pow_nonneg h1T _) (by positivity))]
  congr 2
  have hf2 : (0 : ℝ) < ((n - m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n - m))
  have hfact : (n.factorial : ℝ) / ((n - m).factorial : ℝ) = (n.choose m : ℝ) * (m.factorial : ℝ) := by
    rw [div_eq_iff hf2.ne']
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hm).symm
  rw [hfact]
  field_simp [show (m.factorial : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

theorem lossKrausCorrect_action_of_lt {n m : ℕ} (hm : n < m) (T : ℝ) :
    lossKrausCorrect T m (ket n) = 0 := by
  rw [lossKrausCorrect, LinearMap.smul_apply, LinearMap.comp_apply, annOp_pow_ket_of_lt hm, map_zero, smul_zero]

theorem lossKrausCorrect_diag_inner {n m : ℕ} (hm : m ≤ n) (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    innerFock (lossKrausCorrect T m (ket n)) (lossKrausCorrect T m (ket n)) =
      (((n.choose m : ℝ) * (1 - T) ^ m * T ^ (n - m) : ℝ) : ℂ) := by
  rw [lossKrausCorrect_action hm hT hT1, innerFock_self_smul_ket]
  have hconj : starRingEnd ℂ (Real.sqrt ((n.choose m : ℝ) * (1 - T) ^ m * T ^ (n - m)) : ℂ) =
      ((Real.sqrt ((n.choose m : ℝ) * (1 - T) ^ m * T ^ (n - m)) : ℝ) : ℂ) := by simp
  rw [hconj, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

theorem lossKrausCorrect_off_diag {n m l : ℕ} (hmn : m ≤ n) (hln : l ≤ n) (hml : m ≠ l)
    (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    innerFock (lossKrausCorrect T m (ket n)) (lossKrausCorrect T l (ket n)) = 0 := by
  rw [lossKrausCorrect_action hmn hT hT1, lossKrausCorrect_action hln hT hT1, innerFock_smul_smul_ket]
  have hneq : n - m ≠ n - l := by omega
  simp [hneq]

theorem lossKrausCorrect_basis_completeness (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    ∑ m ∈ Finset.range (n + 1), innerFock (lossKrausCorrect T m (ket n)) (lossKrausCorrect T m (ket n)) =
      (1 : ℂ) := by
  have hterm : ∀ m ∈ Finset.range (n + 1),
      innerFock (lossKrausCorrect T m (ket n)) (lossKrausCorrect T m (ket n)) =
      (((n.choose m : ℝ) * (1 - T) ^ m * T ^ (n - m) : ℝ) : ℂ) := by
    intro m hm
    exact lossKrausCorrect_diag_inner (by simpa using hm) hT hT1
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, loss_binomial_sum_one, Complex.ofReal_one]

theorem lossKrausReversed_half_one_m0 :
    lossKrausReversed (1 / 2) 0 (ket 1) = (Real.sqrt (1 / 2) : ℂ) • ket 1 := by
  simp only [lossKrausReversed, lossPref, LinearMap.smul_apply, LinearMap.comp_apply, pow_zero, Module.End.one_apply, tScale_ket]
  norm_num [lossPref]

theorem lossKrausReversed_half_one_m1 :
    lossKrausReversed (1 / 2) 1 (ket 1) = (1 / 2 : ℂ) • ket 0 := by
  have h1 : annOp (ket 1) = (1 : ℂ) • ket 0 := by simpa using annOp_ket_succ 0
  have hp : lossPref 1 (1 / 2) = Real.sqrt (1 / 2) := by rw [lossPref]; norm_num
  simp only [lossKrausReversed, LinearMap.smul_apply, LinearMap.comp_apply, hp, tScale_ket]
  rw [pow_one, map_smul, h1]
  simp only [smul_smul, pow_one, one_smul]
  rw [← Complex.ofReal_mul]
  have hsq : (Real.sqrt (1 / 2 : ℝ)) * (Real.sqrt (1 / 2 : ℝ)) = (1 / 2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [hsq]
  norm_num

theorem reversed_half_prob_sum_ne_one :
    innerFock (lossKrausReversed (1 / 2) 0 (ket 1)) (lossKrausReversed (1 / 2) 0 (ket 1)) +
    innerFock (lossKrausReversed (1 / 2) 1 (ket 1)) (lossKrausReversed (1 / 2) 1 (ket 1)) ≠ 1 := by
  rw [lossKrausReversed_half_one_m0, lossKrausReversed_half_one_m1, innerFock_self_smul_ket, innerFock_self_smul_ket]
  have h0 : starRingEnd ℂ (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have hstar : starRingEnd ℂ (Real.sqrt (1 / 2 : ℝ) : ℂ) = (Real.sqrt (1 / 2 : ℝ) : ℂ) := by simp
    rw [hstar, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hc : starRingEnd ℂ (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by
    apply Complex.ext
    all_goals simp [Complex.mul_re, Complex.mul_im]
    all_goals norm_num
  rw [h0, hc]
  norm_num

end LossKrausOperatorLevel


end MeasurementKraus
