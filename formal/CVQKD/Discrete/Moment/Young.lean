import CVQKD.Discrete.Moment.Completion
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

theorem power_residual {x a b c : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2)
    (hab : a.HolderConjugate b) (hc : 0 < c) :
    ResidualBound (fun s => (c^a / a) * s^((-x)*a))
      (fun q => ((c⁻¹)^b / b) * q^(x*b)) := by
  intro s q hs hq
  have hy := Real.young_inequality_of_nonneg
    (mul_nonneg hc.le (Real.rpow_nonneg hs.le (-x)))
    (mul_nonneg (inv_nonneg.mpr hc.le) (Real.rpow_nonneg hq.le x)) hab
  rw [Real.mul_rpow hc.le (by positivity),Real.mul_rpow (inv_nonneg.mpr hc.le)
    (by positivity),← Real.rpow_mul hs.le,← Real.rpow_mul hq.le] at hy
  refine (ratio_power hs hq.le hx hx').trans ?_
  have h1 : (q/s)^x = c*s^(-x)*(c⁻¹*q^x) := by
    rw [Real.div_rpow hq.le hs.le,Real.rpow_neg hs.le]
    field_simp
  rw [h1]
  refine hy.trans_eq ?_
  ring

end CVQKD.Discrete
