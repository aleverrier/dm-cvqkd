import CVQKD.Discrete.Assembly.Combined
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

def rescaled (n : ℕ) (η : ℝ) (b : ParameterMatrix → ℂ) (Λ : ParameterMatrix) :=
  (normalizingMass n η : ℂ) * b Λ

def expansionBudget (n K : ℕ) (η : ℝ) := normalizingMass n η / (1 - errorBound n K η)

variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem coefficient_cost {K : ℕ} (b : ParameterMatrix → ℂ)
    (hi : Integrable b (truncatedMeasure n η))
    (h2 : Integrable (fun Λ => ‖b Λ‖^2) (truncatedMeasure n η))
    (he : (∫ Λ, ‖b Λ‖^2 ∂truncatedMeasure n η) ≤ 1 / (1 - errorBound n K η)) :
    MemLp (rescaled n η b) 2 (normalizedMeasure n η) ∧
      (∫ Λ, ‖rescaled n η b Λ‖^2 ∂normalizedMeasure n η) ≤ expansionBudget n K η := by
  have ht := normalizingMass_pos n hn h0 h1
  have hn0 : ENNReal.ofReal (normalizingMass n η) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht
  have hi' : Integrable (rescaled n η b) (normalizedMeasure n η) := by
    rw [normalizedMeasure,integrable_smul_measure
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hn0)]
    exact hi.const_mul _
  have hx (Λ : ParameterMatrix) : ‖rescaled n η b Λ‖^2 = normalizingMass n η ^ 2 * ‖b Λ‖^2 := by
    rw [rescaled,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [memLp_two_iff_integrable_sq_norm hi'.aestronglyMeasurable]
  simp_rw [hx,normalizedMeasure]
  constructor
  · rw [integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr hn0)]
    exact h2.const_mul _
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal ht.le,
    smul_eq_mul,integral_const_mul,← mul_assoc,show (normalizingMass n η)⁻¹ * normalizingMass n η ^ 2 = normalizingMass n η by field_simp]
  exact (mul_le_mul_of_nonneg_left he ht.le).trans_eq (by unfold expansionBudget; ring)

omit [CompleteSpace H] in
theorem normalized_integral (b : ParameterMatrix → ℂ) (f : ParameterMatrix → H)
    (G : Set ParameterMatrix) (hg : MeasurableSet G) :
    (∫ Λ, rescaled n η b Λ • G.indicator f Λ ∂normalizedMeasure n η) =
      ∫ Λ in G, b Λ • f Λ ∂truncatedMeasure n η := by
  have ht := normalizingMass_pos n hn h0 h1
  have he (Λ : ParameterMatrix) : rescaled n η b Λ • G.indicator f Λ =
      normalizingMass n η • G.indicator (fun X => b X • f X) Λ := by
    by_cases h : Λ ∈ G
    · simp only [Set.indicator_of_mem h,rescaled,← Complex.coe_smul,mul_smul]
    · simp [h]
  simp_rw [he]
  rw [normalizedMeasure,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal ht.le,
    integral_smul,inv_smul_smul₀ ht.ne',integral_indicator hg]

end CVQKD.Discrete
