import CVQKD.Discrete.Moment.Spectra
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

theorem power_spectrum (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    {C R z U : ℝ} (hc : 0 ≤ C) (hr : 0 < R) (hz : 0 < z+1)
    (hu : HasSum (fun i => (p i)^(z+1)) U) :
    weightedSpectrum p (fun v => C*(R*v)^z) = ENNReal.ofReal (C * R^z * U) := by
  have hh (i : I) : C * (R*p i)^z * p i = C*R^z * p i^(z+1) := by
    rw [Real.mul_rpow hr.le (hp _),Real.rpow_add_one' (hp _) hz.ne']
    ring
  have hn := mul_nonneg hc (Real.rpow_nonneg hr.le z)
  have he (i : I) : ENNReal.ofReal (C * (R*p i)^z) * ENNReal.ofReal (p i) =
      ENNReal.ofReal (C * R^z * p i^(z+1)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg (mul_nonneg hr.le (hp _)) _)),hh]
  unfold weightedSpectrum
  simp_rw [he]
  have h := hu.mul_left (C*R^z)
  exact ((congrArg ENNReal.ofReal h.tsum_eq).symm.trans
    (ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg hn (Real.rpow_nonneg (hp i) _))
      h.summable)).symm

end CVQKD.Discrete
