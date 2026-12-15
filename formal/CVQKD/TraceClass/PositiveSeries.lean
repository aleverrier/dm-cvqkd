import CVQKD.TraceClass.DensityOrder
import CVQKD.TraceClass.TraceNormApproximation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Positive series converge in the genuine trace norm when their ambient
operator sum and scalar trace sum agree. Completeness of the trace-class
subtype is neither assumed nor used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem rankOneHermitian_smul_complex (c : ℂ) (x : H) :
    rankOneHermitian (c • x) = ‖c‖ ^ 2 • rankOneHermitian x := by
  apply operator_injective
  ext y
  simp only [rankOneHermitian_operator, map_smul, smul_apply,
    InnerProductSpace.rankOne_apply, inner_smul_left]
  change c • ((starRingEnd ℂ c * inner ℂ x y) • x) =
    ((‖c‖ ^ 2 : ℝ) : ℂ) • (inner ℂ x y • x)
  simp only [smul_smul]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  ring

theorem positive_hasSum_of_operator_trace {f : I → HermitianTC H} {T : HermitianTC H}
    (hp : ∀ i, Positive (f i)) (ho : HasSum (fun i => operator (f i)) (operator T))
    (ht : HasSum (fun i => realTrace (f i)) (realTrace T)) : HasSum f T := by
  have herr (s : Finset I) : ‖T - ∑ i ∈ s, f i‖ = realTrace T - ∑ i ∈ s, realTrace (f i) := by
    have hle : operator (∑ i ∈ s, f i) ≤ operator T := by
      simp only [map_sum]
      exact sum_le_hasSum s (fun i _ => (nonneg_iff_isPositive _).mpr (hp i)) ho
    change traceNorm (T - ∑ i ∈ s, f i) = _
    rw [((operator_le_iff_positive_sub _ _).mp hle).traceNorm_eq, map_sub, map_sum]
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [SummationFilter.unconditional, sub_self, ← herr, norm_sub_rev]
    using ht.const_sub (realTrace T)

theorem densityIntegral_count_hasSum [SeparableSpace H]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {f : I → HermitianTC H} (hi : Integrable f Measure.count) (hp : ∀ i, Positive (f i)) :
    HasSum f (densityIntegral f Measure.count) := by
  have hpa : ∀ᵐ i ∂Measure.count, Positive (f i) := Eventually.of_forall hp
  apply positive_hasSum_of_operator_trace hp
  · rw [densityIntegral_operator hi hpa, ambientIntegral,
      integral_countable (ambient_integrable hi)]
    simpa using (integrable_count_iff.mp (ambient_integrable hi)).of_norm.hasSum
  · have hti : Integrable (fun i => realTrace (f i)) Measure.count := traceCLM.integrable_comp hi
    rw [densityIntegral_trace hi hpa, integral_countable hti]
    simpa using (integrable_count_iff.mp hti).of_norm.hasSum

end CVQKD.TraceClass.HermitianTC
