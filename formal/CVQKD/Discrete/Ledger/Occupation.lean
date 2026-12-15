import CVQKD.Discrete.Ledger.Center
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

theorem thermal_power_at_mean {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : ℝ) :
    let m := r/(1-r)
    r^s = Real.exp (-s * Real.log (1+1/m)) := by
  dsimp only
  have ht := sub_pos.mpr hr'
  rw [show 1+1/(r/(1-r)) = r⁻¹ by field_simp; ring,Real.log_inv,Real.rpow_def_of_pos hr]
  ring_nf

theorem drop_at_mean {v x : ℝ} (hv : 0 < v) (hv' : v < 1) :
    let m := v/(1-v)
    coldDrop v x = m - 1/(Real.exp ((1+x) * Real.log (1+1/m))-1) := by
  have he := thermal_power_at_mean hv hv' (1+x)
  dsimp only at he ⊢
  rw [neg_mul,Real.exp_neg] at he
  rw [coldDrop,he]
  congr 1
  let z := Real.exp ((1+x) * Real.log (1+1/(v/(1-v))))
  have hz : z ≠ 0 := (Real.exp_pos _).ne'
  change z⁻¹/(1-z⁻¹) = 1/(z-1)
  have he' : 1-z⁻¹ = (z-1)/z := by rw [sub_div,div_self hz,one_div]
  rw [he',← one_div z,div_div_div_cancel_right₀ hz]

theorem slope_at_mean {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℝ) :
    let m := r/(1-r)
    let p := 1-Real.exp (-x*Real.log (1+1/m))
    opticalSlope r x = p/(1-(1+m)*p) := by
  rw [slope_occupation hr' x, thermal_power_at_mean hr hr' x]

end CVQKD.Discrete
