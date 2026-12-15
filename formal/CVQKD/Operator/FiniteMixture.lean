import CVQKD.Operator.PositiveMixture

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
theorem integrable_rankOne_of_norm_sq {ψ : X → H}
    (hm : AEStronglyMeasurable ψ μ) (hi : Integrable (fun x => ‖ψ x‖ ^ 2) μ) :
    Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ := by
  apply (integrable_norm_iff (aestronglyMeasurable_rankOne hm)).mp
  simpa only [InnerProductSpace.norm_rankOne, ← pow_two] using hi

/-- Finite-dimensional trace agrees with the integrated squared norm, without
normalizing the vectors or assuming the measure is finite. -/
theorem finiteTrace_rankOne_integral {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) :
    (LinearMap.trace ℂ H (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ).toLinearMap).re =
      ∫ x, ‖ψ x‖ ^ 2 ∂μ := by
  let : CompleteSpace H := FiniteDimensional.complete ℂ H
  let b := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  simp_rw [ContinuousLinearMap.coe_coe, diagonal_rankOne_integral hi]
  rw [← integral_finsetSum _ (fun i _ => integrable_diagonal_rankOne hi (b i))]
  congr 1
  funext x
  exact b.sum_sq_norm_inner_right (ψ x)

/-- The full complex finite trace is real and equals the squared-norm integral. -/
theorem finiteTrace_rankOne_integral_complex {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) :
    LinearMap.trace ℂ H (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ).toLinearMap =
      ((∫ x, ‖ψ x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  let : CompleteSpace H := FiniteDimensional.complete ℂ H
  let b := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp_rw [ContinuousLinearMap.coe_coe, complex_diagonal_rankOne_integral hi]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [← integral_finsetSum _ (fun i _ => integrable_diagonal_rankOne hi (b i))]
  congr 1
  funext x
  exact b.sum_sq_norm_inner_right (ψ x)

end CVQKD.Operator
