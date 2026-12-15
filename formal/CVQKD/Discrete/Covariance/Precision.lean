import CVQKD.Discrete.Covariance.Determinant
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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

def warmResidual (Λ : ParameterMatrix) (x : ℝ) :=
  residualVariance (warmFirst Λ x) (warmSecond Λ x) (unconditionalSqueezing Λ) (drift Λ)

def jointMoment (Λ : ParameterMatrix) (x r : ℝ) :=
  (1-conditionalRatio Λ)^x * marginalPower 1 Λ (1-x) /
    (r+(1-r)*warmResidual Λ x)

include hΛ
theorem warm_facts {x : ℝ} (hx : x < 1) :
    0 < warmA Λ x ∧ 0 < warmC Λ x ∧ 1 ≤ warmResidual Λ x ∧
    warmA Λ x * warmB Λ x - ‖warmZ Λ x‖^2 = warmC Λ x ∧
    warmB Λ x + warmA Λ x * ‖drift Λ‖^2 - 2*(conj (drift Λ) * warmZ Λ x).re =
      warmC Λ x * warmResidual Λ x := by
  have hw := unconditionalSqueezing_norm_lt_one Λ hΛ
  have ht := sub_pos.mpr hx
  have a : 0 ≤ warmFirst Λ x := Real.rpow_nonneg (unconditionalFirstRatio_nonneg Λ hΛ) _
  have b : 0 ≤ warmSecond Λ x := Real.rpow_nonneg (unconditionalSecondRatio_nonneg Λ hΛ) _
  have a' : warmFirst Λ x < 1 :=
    Real.rpow_lt_one (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ) ht
  have b' : warmSecond Λ x < 1 :=
    Real.rpow_lt_one (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ) ht
  refine ⟨?_,?_, residualVariance_one a a' b' hw _, squeezed_precision_det a a' b b' hw,
    precision_residual a a' b b' hw _⟩
  · have hg := squeezedThermalGap_pos a a' b b' hw
    unfold warmA squeezedThermalCoeffA
    rw [sub_pos, div_lt_iff₀ hg,one_mul]
    unfold squeezedThermalGap
    nlinarith only [a', mul_nonneg (mul_nonneg a (sub_nonneg.mpr b'.le))
      (sq_nonneg ‖unconditionalSqueezing Λ‖)]
  · have hh : 0 < 1-‖unconditionalSqueezing Λ‖^2 := by
      nlinarith [norm_nonneg (unconditionalSqueezing Λ)]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr a') (sub_pos.mpr b')) hh)
      (squeezedThermalGap_pos a a' b b' hw)

theorem window_facts {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1) :
    0 < windowA Λ x r ∧ 0 < residualPrecision (windowA Λ x r)
      (windowB Λ x r) (windowZ Λ x r) ∧
    windowDet Λ x r = warmC Λ x * (1+(r⁻¹-1)*warmResidual Λ x) := by
  obtain ⟨ha,hc,hw,hd,he⟩ := warm_facts hΛ hx
  have hs : 0 ≤ r⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hr).mpr hr')
  have hp := lt_of_lt_of_le zero_lt_one hw
  have hj : windowDet Λ x r = warmC Λ x * (1+(r⁻¹-1)*warmResidual Λ x) := by
    unfold windowDet windowA windowB windowZ
    rw [added_precision,hd,he]; ring
  have ha' : 0 < windowA Λ x r := add_pos_of_pos_of_nonneg ha hs
  refine ⟨ha',?_,hj⟩
  have hy : 0 < windowDet Λ x r := by rw [hj]; positivity
  unfold windowDet at hy
  rw [residualPrecision, sub_pos,div_lt_iff₀ ha']
  nlinarith only [hy]

end CVQKD.Discrete
