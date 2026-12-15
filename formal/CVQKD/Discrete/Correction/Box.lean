import CVQKD.Discrete.Correction.Interval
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

def intervalFactor (Λ : ParameterMatrix) (x u v : ℝ) :=
  marginalPower 1 Λ (1-x) * thermalPower (conditionalRatio Λ) (1+x) /
    (1+opticalSlope u x*coldDrop v x)

include hΛ in
theorem interval_correction {x u v : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hu : 0 < u) (hu' : u < 1) (ha : unconditionalFirstRatio Λ ≤ u)
    (hb : unconditionalSecondRatio Λ ≤ u) (hv : 0 ≤ v) (hv' : v ≤ conditionalRatio Λ) :
    covarianceFactor Λ x ≤ intervalFactor Λ x u v := by
  have hc := slope_pos hx hx' hu hu'
  refine le_trans (covarianceFactor_le hΛ hx hx' hc.le
    (slope_test hx hx' (unconditionalFirstRatio_nonneg Λ hΛ) ha hu hu')
    (slope_test hx hx' (unconditionalSecondRatio_nonneg Λ hΛ) hb hu hu')) ?_
  have h := conditionalRatio_nonneg Λ hΛ
  have h' := conditionalRatio_lt_one Λ hΛ
  have hm := (marginal_power_sum hΛ 1 (sub_pos.mpr hx')).nonneg
    (fun i => Real.rpow_nonneg (finiteUnconditionalWeight_nonneg 1 Λ hΛ i) _)
  have ht := (thermal_power_sum h h' (by positivity : 0 < 1+x)).nonneg
    (fun i => Real.rpow_nonneg (thermalWeight_nonneg h h' i) _)
  have hd := coldDrop_nonneg hv (hv'.trans_lt h') hx
  exact div_le_div_of_nonneg_left (mul_nonneg hm ht) (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (coldDrop_mono hx hv hv' h') hc.le))

def IntervalTest (n : ℕ) (η R δ : ℝ) (G : Set ParameterMatrix) : Prop :=
  ∀ Λ ∈ truncatedDomain η, Λ ∈ G → ∃ x u v : ℝ,
    0 < x ∧ x < 1 ∧ 0 < u ∧ u < 1 ∧
    unconditionalFirstRatio Λ ≤ u ∧ unconditionalSecondRatio Λ ≤ u ∧
    0 ≤ v ∧ v ≤ conditionalRatio Λ ∧ R^(-x) * (intervalFactor Λ x u v)^n ≤ δ

theorem IntervalTest.sharp {η R δ : ℝ} {G : Set ParameterMatrix}
    (hR : 0 < R) (h : IntervalTest n η R δ G) (hη : η < 1) : CovarianceTest n η R δ G := by
  intro Λ hΛ hG
  obtain ⟨x,u,v,hx,hx',hu,hu',ha,hb,hv,hv',hd⟩ := h Λ hΛ hG
  have hp := truncatedDomain_subset_matrixBall hη hΛ
  obtain ⟨hr,hr',_⟩ := geometricRatio_spec (conditionalRatio_nonneg Λ hp)
    (conditionalRatio_lt_one Λ hp) hx
  refine ⟨x,hx,hx',le_trans ?_ hd⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (jointMoment_nonneg hp hr hr' hx')
      (interval_correction hp hx hx' hu hu' ha hb hv hv') n) (Real.rpow_nonneg hR.le _)

end CVQKD.Discrete
