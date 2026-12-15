import CVQKD.Energy.Definitions
import CVQKD.Operator.PositiveMixture
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The actual bounded-ball integral of ordinary optical coherent projectors.
Global POVM normalization is reused only in its proved weak form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ComplexConjugate
open MeasureTheory Set
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne CVQKD.Operator
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
theorem measurableSet_amplitudeBall (R : ℝ) : MeasurableSet (amplitudeBall M R) :=
  measurableSet_le (continuous_norm.pow 2).measurable measurable_const

omit [DecidableEq M] in
theorem amplitudeBall_eq_closedBall {R : ℝ} (hR : 0 ≤ R) :
    amplitudeBall M R = Metric.closedBall 0 (Real.sqrt R) := by
  ext α
  simp only [amplitudeBall, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor <;> intro h <;>
    nlinarith [Real.sq_sqrt hR, Real.sqrt_nonneg R, norm_nonneg α]

omit [DecidableEq M] in
theorem amplitudeBall_measure_ne_top {R : ℝ} (hR : 0 ≤ R) :
    opticalMeasure M (amplitudeBall M R) ≠ ⊤ := by
  rw [opticalMeasure, Measure.smul_apply, smul_eq_mul, amplitudeBall_eq_closedBall hR]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne

theorem integrableOn_opticalRankOne_ball {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun α : Amplitudes M =>
      InnerProductSpace.rankOne ℂ (opticalCoherent α) (opticalCoherent α))
      (amplitudeBall M R) (opticalMeasure M) := by
  let : IsFiniteMeasure ((opticalMeasure M).restrict (amplitudeBall M R)) :=
    isFiniteMeasure_restrict.mpr (amplitudeBall_measure_ne_top hR)
  exact integrable_rankOne_of_norm_one continuous_opticalCoherent.aestronglyMeasurable
    (Filter.Eventually.of_forall opticalCoherent_norm)

theorem ballEffect_positive {R : ℝ} (hR : 0 ≤ R) : (ballEffect M R).IsPositive :=
  isPositive_rankOne_integral (integrableOn_opticalRankOne_ball hR)

/-- The ball effect has the actual optical weak matrix elements. -/
theorem ballEffect_inner {R : ℝ} (hR : 0 ≤ R) (u v : Space M) :
    inner ℂ u (ballEffect M R v) =
      ∫ α in amplitudeBall M R,
        inner ℂ u (opticalCoherent α) * inner ℂ (opticalCoherent α) v
          ∂opticalMeasure M :=
  inner_rankOne_integral (integrableOn_opticalRankOne_ball hR) u v

theorem ballEffect_quadratic {R : ℝ} (hR : 0 ≤ R) (v : Space M) :
    (inner ℂ v (ballEffect M R v)).re =
      ∫ α in amplitudeBall M R, ‖opticalAmplitude v α‖ ^ 2 ∂opticalMeasure M := by
  rw [ballEffect, diagonal_rankOne_integral (integrableOn_opticalRankOne_ball hR)]
  apply integral_congr_ae
  filter_upwards with α
  congr 1
  exact norm_inner_symm v (opticalCoherent α)

/-- The literal ball integral is an effect on the entire occupation space. -/
theorem ballEffect_le_one {R : ℝ} (hR : 0 ≤ R) : ballEffect M R ≤ 1 := by
  apply (ContinuousLinearMap.le_def _ _).mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨(ContinuousLinearMap.isPositive_one :
    (1 : Space M →L[ℂ] Space M).IsPositive).isSelfAdjoint.sub
      (ballEffect_positive hR).isSelfAdjoint, ?_⟩
  intro v
  have hb : (∫ α in amplitudeBall M R, ‖opticalAmplitude v α‖ ^ 2 ∂opticalMeasure M) ≤
      ‖v‖ ^ 2 := by
    rw [← integral_opticalAmplitude_norm_sq v]
    exact setIntegral_le_integral (integrable_opticalAmplitude_norm_sq v)
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  change 0 ≤ (inner ℂ (v - ballEffect M R v) v).re
  have hv : (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [inner_sub_left, Complex.sub_re, hv,
    (ballEffect_positive hR).inner_left_eq_inner_right, ballEffect_quadratic hR]
  exact sub_nonneg.mpr hb

end CVQKD.Energy
