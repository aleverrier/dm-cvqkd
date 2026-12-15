import CVQKD.Discrete.Ledger.Allocate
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

def thermalNats (r : ℝ) := -Real.log (1-r) - r/(1-r)*Real.log r

def centeredHeat (r s : ℝ) :=
  s*(r/(1-r))*Real.log r - Real.log ((1-r^(1-s))/(1-r))

theorem thermal_vacuum {s : ℝ} (hs : s < 1) :
    thermalNats 0 = 0 ∧ centeredHeat 0 s = 0 := by
  simp [thermalNats,centeredHeat,Real.zero_rpow (sub_pos.mpr hs).ne']

theorem thermal_log_split {r s : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hs : s < 1) :
    0 < thermalPower r (1-s) ∧
    Real.log (thermalPower r (1-s)) = s * thermalNats r + centeredHeat r s := by
  have ht := sub_pos.mpr hr'
  have hu := sub_pos.mpr (Real.rpow_lt_one hr hr' (sub_pos.mpr hs))
  unfold thermalPower
  refine ⟨by positivity,?_⟩
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow ht,Real.log_inv,
    thermalNats,centeredHeat,Real.log_div hu.ne' ht.ne']
  ring

theorem thermal_mean_entropy {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    let m := r/(1-r)
    thermalNats r = (1+m)*Real.log (1+m) - m*Real.log m := by
  dsimp only
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [thermalNats]
  have ht := sub_pos.mpr hr'
  rw [thermalNats,Real.log_div h.ne' ht.ne',show 1+r/(1-r) = (1-r)⁻¹ by field_simp; ring,
    Real.log_inv]
  field_simp
  ring

theorem heat_mean_formula {r s : ℝ} (hr : 0 < r) (hr' : r < 1) :
    let m := r/(1-r)
    let L := Real.log (1+1/m)
    centeredHeat r s = -s*m*L - Real.log (1-m*(Real.exp (s*L)-1)) := by
  have ht := sub_pos.mpr hr'
  dsimp only
  rw [show 1+1/(r/(1-r)) = r⁻¹ by field_simp; ring,Real.log_inv,centeredHeat]
  have he : r^(1-s) = r*Real.exp (s * -Real.log r) := by
    rw [sub_eq_add_neg,Real.rpow_add hr,Real.rpow_one,Real.rpow_def_of_pos hr]
    ring_nf
  rw [he,show (1-r*Real.exp (s * -Real.log r))/(1-r) =
    1-r/(1-r)*(Real.exp (s * -Real.log r)-1) by field_simp; ring]
  ring

end CVQKD.Discrete
