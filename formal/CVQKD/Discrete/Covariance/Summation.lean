import CVQKD.Discrete.Covariance.Diagonal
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

def windowScale (Λ : ParameterMatrix) (x r : ℝ) :=
  windowCoeff Λ x r / Real.pi * (marginalPower 1 Λ (1-x) * warmC Λ x)

def windowFunction (Λ : ParameterMatrix) (x r : ℝ) (y : Outcome 1) (k : ℕ × ℕ) (z : ℂ) :=
  windowCoeff Λ x r * testWindow r (conditionalDisplacement Λ y) z * weightedKernel Λ x z y k

theorem windowFunction_measurable (Λ : ParameterMatrix) (x r : ℝ) (y : Outcome 1) (k : ℕ × ℕ) :
    Measurable (fun z => ENNReal.ofReal (windowFunction Λ x r y k z)) := by
  have hc : Continuous (fun z : ℂ => twoModeCoherent (z,conj (y 0))) := by
    apply continuous_opticalCoherent.comp
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    rintro ⟨i,j⟩
    fin_cases i
    fin_cases j
    · exact continuous_id
    · exact continuous_const
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  unfold windowFunction weightedKernel testWindow opticalScore
  fun_prop

include hΛ in
theorem windowFunction_sum {r x : ℝ} (hr : 0 < r) (hx : x < 1) (y : Outcome 1) (z : ℂ) :
    ∑' k, ENNReal.ofReal (windowFunction Λ x r y k z) =
    ENNReal.ofReal (windowScale Λ x r *
      Real.exp (opticalExponent (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r) z (y 0))) := by
  have hs := (warm_kernel hΛ hx z y).mul_left
    (windowCoeff Λ x r * testWindow r (conditionalDisplacement Λ y) z)
  have hn (k : ℕ × ℕ) : 0 ≤ windowFunction Λ x r y k z :=
    mul_nonneg (mul_nonneg (windowCoeff_nonneg hΛ x hr) (testWindow_pos _ _ _).le)
      (mul_nonneg (Real.rpow_nonneg (unconditionalWeight_nonneg Λ hΛ k) _) (sq_nonneg _))
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable]
  unfold windowFunction
  rw [hs.tsum_eq,optical_diagonal]
  change ENNReal.ofReal (windowCoeff Λ x r * testWindow r (drift Λ * y 0) z *
    (marginalPower 1 Λ (1-x) * (warmC Λ x *
      Real.exp (opticalExponent (warmA Λ x) (warmB Λ x) (warmZ Λ x) z (y 0))))) = _
  rw [← window_exponent,Real.exp_add,testWindow,windowScale]
  congr 1
  ring

def oneMoment (Λ : ParameterMatrix) (x : ℝ) (y : Outcome 1) :=
  ENNReal.ofReal (gaussianDensity 1 (bobVariance Λ) y) *
    ∑' k, ∑' j, ENNReal.ofReal (oneCost Λ x y k j)

include hΛ in
theorem oneMoment_bound {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1)
    (ht : conditionalRatio Λ ^ x ≤ r) (y : Outcome 1) :
    oneMoment Λ x y ≤ ∫⁻ z : ℂ, ENNReal.ofReal (windowScale Λ x r *
      Real.exp (opticalExponent (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r) z (y 0))) := by
  rw [oneMoment,← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum (window_row hΛ hr hr' hx ht y)) ?_
  have h := lintegral_tsum (μ := (volume : Measure ℂ))
    (f := fun k z => ENNReal.ofReal (windowFunction Λ x r y k z))
    (fun k => (windowFunction_measurable Λ x r y k).aemeasurable)
  simp_rw [windowFunction_sum hΛ hr hx] at h
  exact h.ge

end CVQKD.Discrete
