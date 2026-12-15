import CVQKD.Parallel.Probability.Confidence
import CVQKD.Resolution.Reproducing

/-! Closedness, compactness, and measurable actual-component membership for
the literal physical confidence region. No statistical premise is introduced. -/
noncomputable section
open scoped ComplexConjugate CVQKD.Resolution
open MeasureTheory Set
namespace CVQKD.Parallel.Probability
open CVQKD.Fock CVQKD.Components

/-- Actual parameter membership is measurable on the entire parameter space;
in particular this can be restricted to the unchanged original parameter law. -/
theorem measurable_componentParameters : Measurable componentParameters := by
  let : SecondCountableTopology ParameterMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have hl : Measurable leftCovariance := by
    exact CVQKD.Resolution.measurable_matrix_inverse.comp
      (show Continuous (fun Λ : ParameterMatrix => 1 - Λ * Λ.conjTranspose) by fun_prop).measurable
  have hr : Measurable rightCovariance := by
    exact CVQKD.Resolution.measurable_matrix_inverse.comp
      (show Continuous (fun Λ : ParameterMatrix => 1 - Λ.conjTranspose * Λ) by fun_prop).measurable
  have hc : Measurable crossCovariance := hl.mul measurable_id

  apply measurable_pi_lambda
  intro j
  fin_cases j <;> dsimp [componentParameters, aliceVariance, bobVariance, recordedCorrelation]
  all_goals fun_prop

theorem measurableSet_component_mem_confidence (n : ℕ) (u : ℝ)
    (lo hi : Fin 4 → ℝ) :
    MeasurableSet {Λ : ParameterMatrix | componentParameters Λ ∈ confidenceSet n u lo hi} :=
  (measurableSet_confidenceSet n u lo hi).preimage measurable_componentParameters

end CVQKD.Parallel.Probability
