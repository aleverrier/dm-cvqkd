import CVQKD.Discrete.Correction.Slope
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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ in
theorem residual_lower {c x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hc : 0 ≤ c) (hca : SlopeTest (unconditionalFirstRatio Λ) x c)
    (hcb : SlopeTest (unconditionalSecondRatio Λ) x c) :
    let t := conditionalRatio Λ
    1/(1-t) + c*t/(1-t)^2 ≤ warmResidual Λ x := by
  have ha := unconditionalFirstRatio_nonneg Λ hΛ
  have ha' := unconditionalFirstRatio_lt_one Λ hΛ
  have hb := unconditionalSecondRatio_nonneg Λ hΛ
  have hb' := unconditionalSecondRatio_lt_one Λ hΛ
  have hw := unconditionalSqueezing_norm_lt_one Λ hΛ
  have hg := squeezedThermalGap_pos ha ha' hb hb' hw
  have hD := modeGap_pos ha ha' hb' (sq_nonneg ‖unconditionalSqueezing Λ‖)
  have hu : 0 ≤ 1-‖unconditionalSqueezing Λ‖^2 := by
    nlinarith [norm_nonneg (unconditionalSqueezing Λ)]
  dsimp only [warmResidual,warmFirst,warmSecond]
  rw [(physical_shift hΛ).1,(physical_shift hΛ).2,shifted_residual ha ha' hb' hw x,
    conditional_identity (show 0 < 1 - unconditionalFirstRatio Λ * unconditionalSecondRatio Λ *
      ‖unconditionalSqueezing Λ‖^2 from hg) hD]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (combined_raised ha ha' hb hb' (sq_nonneg _) hx hx' hc hca hcb)
      hu) (sq_nonneg _))

/-- Occupation removed by the normalized conditional thermal power. -/
def coldDrop (t x : ℝ) :=
  t/(1-t) - t^(1+x)/(1-t^(1+x))

theorem conditional_product {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    t^(1+x) = t * geometricRatio t x := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow (by positivity : 1+x ≠ 0),zero_mul]
  · rw [geometricRatio,if_neg he.ne',Real.rpow_add he,Real.rpow_one]

theorem coldDrop_eq {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x) :
    let r := geometricRatio t x
    coldDrop t x = t*(1-r)/((1-t)*(1-t*r)) := by
  intro r
  have hp := sub_pos.mpr ht'
  have hg : 0 < 1-t*r := by
    unfold r
    rw [← conditional_product ht hx]
    exact sub_pos.mpr (Real.rpow_lt_one ht ht' (by positivity))
  rw [coldDrop,conditional_product ht hx]
  change t/(1-t) - t*r/(1-t*r) = _
  field_simp
  ring

end CVQKD.Discrete
