import CVQKD.Discrete.Correction.Derivative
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

def opticalSlope (u x : ℝ) := (1-u)*(1-u^x) / (u^x-u)

theorem slope_pos {x u : ℝ} (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) (hu' : u < 1) :
    0 < opticalSlope u x := by
  have hh := Real.rpow_lt_rpow_of_exponent_gt hu hu' hx'
  rw [Real.rpow_one] at hh
  exact div_pos (mul_pos (sub_pos.mpr hu') (sub_pos.mpr (Real.rpow_lt_one hu.le hu' hx)))
    (sub_pos.mpr hh)

theorem slope_test {x t u : ℝ} (hx : 0 < x) (hx' : x < 1)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : 0 < u) (hu' : u < 1) :
    SlopeTest t x (opticalSlope u x) := by
  have hh := Real.rpow_lt_rpow_of_exponent_gt hu hu' hx'
  rw [Real.rpow_one] at hh
  have ht' := htu.trans_lt hu'
  have he (v : ℝ) (hv : 0 ≤ v) (hv' : v < 1) :
      thermalReciprocal x v - thermalReciprocal 1 v =
      (v^x-v)/((1-v)*(1-v^x)) := by
    have hg := sub_pos.mpr hv'
    have hq := sub_pos.mpr (Real.rpow_lt_one hv hv' hx)
    rw [thermalReciprocal,thermalReciprocal,Real.rpow_one]
    field_simp
    ring
  have h := reciprocal_difference hx hx'.le ht htu hu'
  rw [he t ht ht',he u hu.le hu',
    div_le_div_iff₀ (mul_pos (sub_pos.mpr ht') (sub_pos.mpr (Real.rpow_lt_one ht ht' hx)))
      (mul_pos (sub_pos.mpr hu') (sub_pos.mpr (Real.rpow_lt_one hu.le hu' hx)))] at h
  unfold SlopeTest opticalSlope
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hh)]
  linear_combination h

theorem coldDrop_mono {x t u : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (htu : t ≤ u)
    (hu : u < 1) : coldDrop t x ≤ coldDrop u x := by
  have he (v : ℝ) (hv : 0 ≤ v) (hv' : v < 1) :
      thermalReciprocal 1 v - thermalReciprocal (1+x) v = coldDrop v x := by
    have hp := sub_pos.mpr hv'
    have hq := sub_pos.mpr (Real.rpow_lt_one hv hv' (by positivity : 0 < 1+x))
    rw [thermalReciprocal,thermalReciprocal,Real.rpow_one,coldDrop]
    field_simp
    ring
  have h := reciprocal_difference zero_lt_one (show 1 ≤ 1+x by linarith) ht htu hu
  rwa [he t ht (htu.trans_lt hu),he u (ht.trans htu) hu] at h

end CVQKD.Discrete
