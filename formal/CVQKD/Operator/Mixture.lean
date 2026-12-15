import CVQKD.Operator.Domain
import CVQKD.Operator.PositiveMixture
import Mathlib.Data.Finsupp.Encodable

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Filter
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

/-- Strong measurability is obtained from the actual convergent finite-sector sums. -/
theorem aestronglyMeasurable_normalizedCoherent (n : ℕ) (hn : 0 < n)
    {η : ℝ} (hη : η < 1) :
    AEStronglyMeasurable (normalizedCoherent n) (truncatedMeasure n η) := by
  apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun K A => coherentPrefactor n A • ∑ k ∈ Finset.range K, coherentSector n k A)
  · intro K
    have hc : Continuous (fun A : ParameterMatrix =>
        coherentPrefactor n A • ∑ k ∈ Finset.range K, coherentSector n k A) := by
      exact ((continuous_normalizingDeterminant.sqrt).pow n).smul
        (continuous_finsetSum _ (fun k _ => continuous_coherentSector n k))
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
    exact (tendsto_unnormalizedCoherent n hn A hA).const_smul (coherentPrefactor n A)

theorem ae_norm_normalizedCoherent (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1) :
    ∀ᵐ A ∂truncatedMeasure n η, ‖normalizedCoherent n A‖ = 1 :=
  (ae_mem_matrixBall_truncatedMeasure n hη).mono (fun A hA => normalizedCoherent_norm n hn A hA)

theorem integrable_coherentRankOne (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1) :
    Integrable (coherentRankOne n) (truncatedMeasure n η) := by
  let := isFiniteMeasure_truncatedMeasure n hη
  exact integrable_rankOne_of_norm_one (aestronglyMeasurable_normalizedCoherent n hn hη)
    (ae_norm_normalizedCoherent n hn hη)

theorem integrable_coherentMatrixElement (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1)
    (u v : PhysicalSpace n) :
    Integrable (fun A => inner ℂ u (normalizedCoherent n A) * inner ℂ (normalizedCoherent n A) v)
      (truncatedMeasure n η) :=
  integrable_rankOne_matrixElement (integrable_coherentRankOne n hn hη) u v

/-- Matrix elements commute with this genuine operator-valued Bochner integral. -/
theorem truncatedOperator_inner (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1)
    (u v : PhysicalSpace n) :
    inner ℂ u (truncatedOperator n η v) =
      ∫ A, inner ℂ u (normalizedCoherent n A) * inner ℂ (normalizedCoherent n A) v
        ∂truncatedMeasure n η :=
  inner_rankOne_integral (integrable_coherentRankOne n hn hη) u v

theorem truncatedOperator_diagonal (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1)
    (u : PhysicalSpace n) :
    (inner ℂ u (truncatedOperator n η u)).re =
      ∫ A, ‖inner ℂ u (normalizedCoherent n A)‖ ^ 2 ∂truncatedMeasure n η :=
  diagonal_rankOne_integral (integrable_coherentRankOne n hn hη) u

theorem truncatedOperator_isPositive (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1) :
    (truncatedOperator n η).IsPositive :=
  isPositive_rankOne_integral (integrable_coherentRankOne n hn hη)

/-- The full mixture has finite, basis-independent positive trace equal to its mass. -/
theorem truncatedOperator_trace_eq_measure (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1) :
    positiveOperatorTrace (truncatedOperator n η) = truncatedMeasure n η Set.univ := by
  let := isFiniteMeasure_truncatedMeasure n hη
  let : Countable (Occupation (PhysicalModes n)) :=
    inferInstanceAs (Countable (PhysicalModes n →₀ ℕ))
  exact trace_rankOne_integral_eq_mass (occupationBasis (ι := Occupation (PhysicalModes n)))
    (aestronglyMeasurable_normalizedCoherent n hn hη) (ae_norm_normalizedCoherent n hn hη)

theorem truncatedOperator_trace_lt_top (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1) :
    positiveOperatorTrace (truncatedOperator n η) < ⊤ := by
  let := isFiniteMeasure_truncatedMeasure n hη
  rw [truncatedOperator_trace_eq_measure n hn hη]
  exact measure_lt_top _ _

end CVQKD.Operator
