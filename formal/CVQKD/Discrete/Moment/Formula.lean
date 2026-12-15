import CVQKD.Discrete.Moment.Marginals
import CVQKD.Discrete.Moment.Weights
import CVQKD.Discrete.Moment.Young
import CVQKD.Discrete.Moment.Values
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

/-- Explicit finite formula for the averaged squared Hilbert–Schmidt
error of the actual Gaussian filter, for any fixed domain basis. -/
theorem gaussian_error {n : ℕ} (hn : 0 < n) {Λ : ParameterMatrix}
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {K : Type*}
    (d : HilbertBasis K ℂ (Space (Fin n))) {R x a b c : ℝ} (hR : 0 < R)
    (hx : 0 ≤ x) (hx' : x ≤ 2) (hab : a.HolderConjugate b)
    (hm : x*a < 1) (hc : 0 < c) :
    filterCost hn hΛ hR d ≤ ENNReal.ofReal (errorFormula n Λ R x a b c) := by
  have ha := hab.left_pos
  have hb := hab.right_pos
  have hm' : 0 < -x*a + 1 := by linarith
  have hq : 0 < x*b + 1 := by positivity
  have H := marginal_bound hΛ hn d hR (power_residual hx hx' hab hc)
  have hc' : 0 ≤ c^a / a := by positivity
  have hd : 0 ≤ (c⁻¹)^b / b := by positivity
  have hp := marginal_power_sum hΛ n hm'
  have ht := conditional_power_sum hΛ n hq
  have h1 := power_spectrum _ (finiteUnconditionalWeight_nonneg n Λ hΛ) hc' hR hm' hp
  have h2 := power_spectrum _ (finiteConditionalWeight_nonneg n Λ hΛ) hd zero_lt_one hq ht
  simp only [one_mul,Real.one_rpow,mul_one] at h2
  rw [h1,h2] at H
  have hp0 : 0 ≤ marginalPower n Λ (-x*a+1) :=
    hp.nonneg (fun i => Real.rpow_nonneg (finiteUnconditionalWeight_nonneg n Λ hΛ i) _)
  have ht0 : 0 ≤ conditionalPower n Λ (x*b+1) :=
    ht.nonneg (fun i => Real.rpow_nonneg (finiteConditionalWeight_nonneg n Λ hΛ i) _)
  rw [errorFormula,ENNReal.ofReal_add (mul_nonneg (mul_nonneg hc'
    (Real.rpow_nonneg hR.le _)) hp0) (mul_nonneg hd ht0)]
  exact H

end CVQKD.Discrete
