import CVQKD.Components.RetainedKernelIntegral
import CVQKD.Components.PrecisionAlgebra
import CVQKD.Components.ClassicalGaussian

/-! The actual unaccepted joint classical output law, obtained from the original
full retained-Eve optical integral. The covariance expressions are identified
with this output, without assuming a Gaussian family or discarding Eve. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private def precisionExponent (Λ : ParameterMatrix) (x y : ℂ) : ℝ :=
  -alicePrecision Λ * ‖x‖ ^ 2 - bobPrecision Λ * ‖y‖ ^ 2 +
    2 * (precisionCorrelation Λ * conj x * y).re

private theorem eliminated_exponent_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (x y : ℂ) :
    honestExponent Λ x y + (‖Λ 1 0 * y‖ ^ 2 +
      ‖Λ 0 1 * conj x + Λ 1 1 * conj (Λ 1 0 * y)‖ ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) =
      precisionExponent Λ x y := by
  change honestExponent Λ x y + (‖Λ 1 0 * y‖ ^ 2 +
      ‖Λ 0 1 * conj x + Λ 1 1 * conj (Λ 1 0 * y)‖ ^ 2 / evePairGap Λ) = _
  unfold precisionExponent honestExponent alicePrecision bobPrecision precisionCorrelation
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp [(evePairGap_pos Λ hΛ).ne']
  unfold evePairGap
  simp only [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem classical_exponent_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (x y : ℂ) :
    -‖y‖ ^ 2 / bobVariance Λ -
      ‖x - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * y‖ ^ 2 /
        schurVariance Λ = precisionExponent Λ x y := by
  rw [conditionalShift_eq_precision Λ hΛ, bobVariance_eq_precision Λ hΛ,
    schurVariance_eq_inv_alicePrecision Λ hΛ]
  have he := precisionDeterminant_eq Λ hΛ
  unfold precisionExponent
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp [(alicePrecision_pos Λ hΛ).ne', (precisionDeterminant_pos Λ hΛ).ne']
  simp only [Complex.sq_norm, Complex.normSq_apply] at he
  nlinarith

private theorem scalar_classical_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (x y : ℂ) :
    scalarGaussianDensity (bobVariance Λ) y *
      scalarGaussianDensity (schurVariance Λ)
        (x - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * y) =
      precisionDeterminant Λ / Real.pi ^ 2 * Real.exp (precisionExponent Λ x y) := by
  have hc : (Real.pi * bobVariance Λ)⁻¹ * (Real.pi * schurVariance Λ)⁻¹ =
      precisionDeterminant Λ / Real.pi ^ 2 := by
    calc
      _ = (1 / (bobVariance Λ * schurVariance Λ)) / Real.pi ^ 2 := by
        simp only [mul_inv_rev, div_eq_mul_inv, pow_two]
        ring
      _ = _ := by rw [inv_bobVariance_mul_schurVariance Λ hΛ]
  have he : -‖y‖ ^ 2 / bobVariance Λ +
      -‖x - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * y‖ ^ 2 /
        schurVariance Λ = precisionExponent Λ x y := by
    simpa only [neg_div, sub_eq_add_neg] using classical_exponent_eq_precision Λ hΛ x y
  unfold scalarGaussianDensity
  calc
    _ = ((Real.pi * bobVariance Λ)⁻¹ * (Real.pi * schurVariance Λ)⁻¹) *
        Real.exp (-‖y‖ ^ 2 / bobVariance Λ +
          -‖x - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * y‖ ^ 2 /
            schurVariance Λ) := by simp only [Real.exp_add]; ring
    _ = _ := by rw [hc, he]

private theorem scalar_eliminated_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (x y : ℂ) :
    (normalizingDeterminant Λ / Real.pi ^ 4) * Real.exp (honestExponent Λ x y) *
      ((Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) *
        Real.exp (‖Λ 1 0 * y‖ ^ 2 +
          ‖Λ 0 1 * conj x + Λ 1 1 * conj (Λ 1 0 * y)‖ ^ 2 /
            (1 - ‖Λ 1 1‖ ^ 2))) =
      precisionDeterminant Λ / Real.pi ^ 2 * Real.exp (precisionExponent Λ x y) := by
  have hc : (normalizingDeterminant Λ / Real.pi ^ 4) *
      (Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) = precisionDeterminant Λ / Real.pi ^ 2 := by
    unfold precisionDeterminant evePairGap
    field_simp [Real.pi_ne_zero]
  calc
    _ = ((normalizingDeterminant Λ / Real.pi ^ 4) *
        (Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2))) *
        Real.exp (honestExponent Λ x y + (‖Λ 1 0 * y‖ ^ 2 +
          ‖Λ 0 1 * conj x + Λ 1 1 * conj (Λ 1 0 * y)‖ ^ 2 /
            (1 - ‖Λ 1 1‖ ^ 2))) := by simp only [Real.exp_add]; ring
    _ = _ := by rw [hc, eliminated_exponent_eq_precision Λ hΛ x y]

/-- The exact pointwise ordinary-volume law of the original full unaccepted
joint output. The retained Eve system is traced only after the genuine optical
integral has been evaluated, and every original matrix-ball parameter is covered. -/
theorem componentDensity_trace_eq_classicalDensity (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (z : Records n) :
    realTrace (componentDensity n Set.univ Λ z) = classicalDensity n Λ z := by
  rw [componentDensity_trace_product n hn Λ hΛ (eveEntry_norm_sq_lt_one Λ hΛ) z,
    classicalDensity_eq_prod]
  have hp : (Real.pi ^ (4 * n))⁻¹ * (normalizingDeterminant Λ ^ n * honestFactor n Λ z) *
      (∏ r : Fin n, (Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) *
        Real.exp (‖Λ 1 0 * z.2 r‖ ^ 2 +
          ‖Λ 0 1 * conj (z.1 r) + Λ 1 1 * conj (Λ 1 0 * z.2 r)‖ ^ 2 /
            (1 - ‖Λ 1 1‖ ^ 2))) =
      ∏ r : Fin n, (normalizingDeterminant Λ / Real.pi ^ 4) *
        Real.exp (honestExponent Λ (z.1 r) (z.2 r)) *
          ((Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) *
            Real.exp (‖Λ 1 0 * z.2 r‖ ^ 2 +
              ‖Λ 0 1 * conj (z.1 r) + Λ 1 1 * conj (Λ 1 0 * z.2 r)‖ ^ 2 /
                (1 - ‖Λ 1 1‖ ^ 2))) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, honestFactor, div_pow, pow_mul]
    ring
  rw [hp]
  apply Finset.prod_congr rfl
  intro r hr
  rw [scalar_eliminated_eq_precision Λ hΛ, scalar_classical_eq_precision Λ hΛ]

end CVQKD.Components
