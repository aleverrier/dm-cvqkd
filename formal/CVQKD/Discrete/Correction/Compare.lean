import CVQKD.Discrete.Correction.Correction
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

theorem power_balance {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x)
    (c : ℝ) :
    let r := geometricRatio t x
    r+(1-r)*(1/(1-t)+c*t/(1-t)^2) =
      (1-t^(1+x))/(1-t) * (1+c*coldDrop t x) := by
  intro r
  have hp := sub_pos.mpr ht'
  have hg : 0 < 1-t*r := by
    unfold r
    rw [← conditional_product ht hx]
    exact sub_pos.mpr (Real.rpow_lt_one ht ht' (by positivity))
  rw [coldDrop_eq ht ht' hx,conditional_product ht hx]
  change _ = (1-t*r)/(1-t) * (1+c*(t*(1-r)/((1-t)*(1-t*r))))
  have hh : (1-t*r)/(1-t) * (c*(t*(1-r)/((1-t)*(1-t*r)))) =
      c*t*(1-r)/(1-t)^2 := by
    field_simp
  conv_rhs => rw [mul_add, hh]
  field_simp
  ring

theorem coldDrop_nonneg {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x) :
    0 ≤ coldDrop t x := by
  obtain ⟨_,hr,_⟩ := geometricRatio_spec ht ht' hx
  have hg := sub_pos.mpr (Real.rpow_lt_one ht ht' (by positivity : 0 < 1+x))
  rw [conditional_product ht hx] at hg
  rw [coldDrop_eq ht ht' hx]
  exact div_nonneg (mul_nonneg ht (sub_nonneg.mpr hr))
    (mul_nonneg (sub_nonneg.mpr ht'.le) hg.le)

theorem factor_balance {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x)
    (P c : ℝ) (hc : 0 ≤ c) :
    let r := geometricRatio t x
    (1-t)^x * P / (r+(1-r)*(1/(1-t)+c*t/(1-t)^2)) =
      P * thermalPower t (1+x) / (1+c*coldDrop t x) := by
  have hp := sub_pos.mpr ht'
  have hg := sub_pos.mpr (Real.rpow_lt_one ht ht' (by positivity : 0 < 1+x))
  have hs := coldDrop_nonneg ht ht' hx
  have hz : 0 < 1+c*coldDrop t x := by positivity
  intro r
  unfold r
  rw [power_balance ht ht' hx,thermalPower,Real.rpow_add hp,Real.rpow_one]
  field_simp

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

def correctedProduct (Λ : ParameterMatrix) (x c : ℝ) :=
  marginalPower 1 Λ (1-x) * thermalPower (conditionalRatio Λ) (1+x) /
    (1+c*coldDrop (conditionalRatio Λ) x)

include hΛ in
theorem covarianceFactor_le {c x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hc : 0 ≤ c) (hca : SlopeTest (unconditionalFirstRatio Λ) x c)
    (hcb : SlopeTest (unconditionalSecondRatio Λ) x c) :
    covarianceFactor Λ x ≤ correctedProduct Λ x c := by
  have ha := conditionalRatio_nonneg Λ hΛ
  have ha' := conditionalRatio_lt_one Λ hΛ
  have hm := (marginal_power_sum hΛ 1 (sub_pos.mpr hx')).nonneg
    (fun i => Real.rpow_nonneg (finiteUnconditionalWeight_nonneg 1 Λ hΛ i) _)
  have ht := sub_pos.mpr ha'
  obtain ⟨hr,hr',_⟩ := geometricRatio_spec ha ha' hx
  have hu := sub_nonneg.mpr hr'
  unfold covarianceFactor jointMoment correctedProduct
  rw [← factor_balance ha ha' hx _ _ hc]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (residual_lower hΛ hx hx' hc hca hcb) hu)

end CVQKD.Discrete
