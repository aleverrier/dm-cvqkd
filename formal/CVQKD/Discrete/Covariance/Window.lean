import CVQKD.Discrete.Covariance.Weight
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

def windowCoeff (Λ : ParameterMatrix) (x r : ℝ) :=
  (1-conditionalRatio Λ)^x / r * Real.pi⁻¹

include hΛ in
theorem windowCoeff_nonneg (x : ℝ) {r : ℝ} (hr : 0 < r) : 0 ≤ windowCoeff Λ x r :=
  mul_nonneg (div_nonneg (Real.rpow_nonneg
    (sub_nonneg.mpr (conditionalRatio_lt_one Λ hΛ).le) _) hr.le) (by positivity)

include hΛ in
theorem window_row {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1)
    (ht : conditionalRatio Λ ^ x ≤ r) (y : Outcome 1) (k : ℕ × ℕ) :
    ENNReal.ofReal (gaussianDensity 1 (bobVariance Λ) y) *
      (∑' j, ENNReal.ofReal (oneCost Λ x y k j)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (windowCoeff Λ x r *
        testWindow r (conditionalDisplacement Λ y) z * weightedKernel Λ x z y k) := by
  let p := unconditionalWeight Λ k
  let c := (1-conditionalRatio Λ)^x / r * p^(-x) / p
  let u := honestSlice Λ y k
  let m := conditionalDisplacement Λ y
  have hp := unconditionalWeight_nonneg Λ hΛ k
  have ha := conditionalRatio_nonneg Λ hΛ
  have hb := conditionalRatio_lt_one Λ hΛ
  have hc : 0 ≤ c := div_nonneg
    (mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hb.le) _) hr.le)
      (Real.rpow_nonneg hp _)) hp
  have hg := gaussianDensity_strictPositive 1
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  have hw : (∑' j, ENNReal.ofReal (oneCost Λ x y k j)) ≤ ENNReal.ofReal c *
      ∫⁻ z : ℂ, ENNReal.ofReal (testWindow r m z * ‖inner ℂ (oneModeCoherent z) u‖^2) := by
    rw [← geometric_parseval hr hr',← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro j
    rw [← ENNReal.ofReal_mul hc,oneCost,columnMoment,slice_conditional]
    exact ENNReal.ofReal_le_ofReal (shadow_coefficient hr ha hb hp ht j _)
  refine le_trans (mul_le_mul' le_rfl hw) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul hg.le]
  exact le_of_eq (congrArg ENNReal.ofReal (slice_kernel (r := r) hΛ hx y z k))

end CVQKD.Discrete
