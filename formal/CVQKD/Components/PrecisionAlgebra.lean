import CVQKD.Components.ClassicalDefinitions
import CVQKD.Components.ParameterBounds

/-! Exact finite inverse/cofactor algebra connecting the fixed precision
expressions with the fixed covariance expressions. No Gaussian law or spectral
classification is asserted here. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
open Matrix
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Resolution

private theorem leftDefect_diag_one (Λ : ParameterMatrix) :
    ((1 - Λ * Λ.conjTranspose) 1 1).re =
      1 - ‖Λ 1 0‖ ^ 2 - ‖Λ 1 1‖ ^ 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  ring

private theorem rightDefect_diag_one (Λ : ParameterMatrix) :
    ((1 - Λ.conjTranspose * Λ) 1 1).re =
      1 - ‖Λ 0 1‖ ^ 2 - ‖Λ 1 1‖ ^ 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  ring

theorem eveEntry_norm_sq_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : ‖Λ 1 1‖ ^ 2 < 1 := by
  have h := (Complex.lt_def.mp (hΛ.diag_pos (i := 1))).1
  rw [leftDefect_diag_one, Complex.zero_re] at h
  nlinarith [sq_nonneg ‖Λ 1 0‖]

theorem evePairGap_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < evePairGap Λ :=
  sub_pos.mpr (eveEntry_norm_sq_lt_one Λ hΛ)

theorem alicePrecision_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < alicePrecision Λ := by
  have hq := evePairGap_pos Λ hΛ
  have h := (Complex.lt_def.mp ((rightDefect_posDef Λ hΛ).diag_pos (i := 1))).1
  rw [rightDefect_diag_one, Complex.zero_re] at h
  unfold alicePrecision
  apply sub_pos.mpr
  apply (div_lt_one hq).mpr
  unfold evePairGap
  linarith

theorem bobPrecision_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < bobPrecision Λ := by
  have hq := evePairGap_pos Λ hΛ
  have h := (Complex.lt_def.mp (hΛ.diag_pos (i := 1))).1
  rw [leftDefect_diag_one, Complex.zero_re] at h
  unfold bobPrecision
  apply sub_pos.mpr
  apply (div_lt_one hq).mpr
  unfold evePairGap
  linarith

theorem precisionDeterminant_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < precisionDeterminant Λ :=
  div_pos (normalizingDeterminant_pos Λ hΛ) (evePairGap_pos Λ hΛ)

private theorem det_leftDefect (Λ : ParameterMatrix) :
    (1 - Λ * Λ.conjTranspose).det = (normalizingDeterminant Λ : ℂ) :=
  det_one_sub_self_mul_conjTranspose Λ

private theorem leftCovariance_zero_zero (Λ : ParameterMatrix) :
    leftCovariance Λ 0 0 =
      (((evePairGap Λ - ‖Λ 1 0‖ ^ 2) / normalizingDeterminant Λ : ℝ) : ℂ) := by
  unfold leftCovariance
  rw [Matrix.inv_def, det_leftDefect]
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, evePairGap]
  ring

private theorem rightCovariance_zero_zero (Λ : ParameterMatrix) :
    rightCovariance Λ 0 0 =
      (((evePairGap Λ - ‖Λ 0 1‖ ^ 2) / normalizingDeterminant Λ : ℝ) : ℂ) := by
  have h := leftCovariance_zero_zero Λ.conjTranspose
  simpa only [leftCovariance, rightCovariance, conjTranspose_conjTranspose,
    normalizingDeterminant_conjTranspose, evePairGap, conjTranspose_apply,
    Complex.star_def, Complex.norm_conj] using h

theorem aliceVariance_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    aliceVariance Λ = bobPrecision Λ / precisionDeterminant Λ := by
  rw [aliceVariance, leftCovariance_zero_zero, Complex.ofReal_re]
  unfold bobPrecision precisionDeterminant
  field_simp [(evePairGap_pos Λ hΛ).ne', (normalizingDeterminant_pos Λ hΛ).ne']

theorem bobVariance_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    bobVariance Λ = alicePrecision Λ / precisionDeterminant Λ := by
  rw [bobVariance, rightCovariance_zero_zero, Complex.ofReal_re]
  unfold alicePrecision precisionDeterminant
  field_simp [(evePairGap_pos Λ hΛ).ne', (normalizingDeterminant_pos Λ hΛ).ne']

private theorem crossCovariance_zero_zero (Λ : ParameterMatrix) :
    crossCovariance Λ 0 0 =
      (Λ 0 0 * (1 - Λ 1 1 * conj (Λ 1 1)) +
        Λ 0 1 * conj (Λ 1 1) * Λ 1 0) / (normalizingDeterminant Λ : ℂ) := by
  unfold crossCovariance leftCovariance
  rw [Matrix.inv_def, det_leftDefect]
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem crossCovariance_eq_precisionCorrelation (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    crossCovariance Λ 0 0 = precisionCorrelation Λ / (precisionDeterminant Λ : ℂ) := by
  rw [crossCovariance_zero_zero]
  have hq : (evePairGap Λ : ℂ) ≠ 0 := by exact_mod_cast (evePairGap_pos Λ hΛ).ne'
  have hd : (normalizingDeterminant Λ : ℂ) ≠ 0 := by
    exact_mod_cast (normalizingDeterminant_pos Λ hΛ).ne'
  have he : (evePairGap Λ : ℂ) = 1 - Λ 1 1 * conj (Λ 1 1) := by
    simp [evePairGap, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold precisionCorrelation precisionDeterminant
  push_cast
  field_simp [hq, hd]
  rw [he]

theorem recordedCorrelation_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    recordedCorrelation Λ = conj (precisionCorrelation Λ) / (precisionDeterminant Λ : ℂ) := by
  rw [recordedCorrelation, crossCovariance_eq_precisionCorrelation Λ hΛ]
  simp

private theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

/-- The exact precision determinant identity, with the zero-correlation case
included and no division by the parameter matrix. -/
theorem precisionDeterminant_eq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    alicePrecision Λ * bobPrecision Λ - ‖precisionCorrelation Λ‖ ^ 2 =
      precisionDeterminant Λ := by
  have hq : (evePairGap Λ : ℂ) ≠ 0 := by exact_mod_cast (evePairGap_pos Λ hΛ).ne'
  have he : (evePairGap Λ : ℂ) = 1 - Λ 1 1 * conj (Λ 1 1) := by
    simp [evePairGap, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, ofReal_norm_sq]
  unfold alicePrecision bobPrecision precisionCorrelation precisionDeterminant
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
    ofReal_norm_sq, map_add]
  rw [← det_leftDefect]
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [hq]
  rw [he]
  ring

theorem precisionSchurDeterminant_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    0 < alicePrecision Λ * bobPrecision Λ - ‖precisionCorrelation Λ‖ ^ 2 := by
  rw [precisionDeterminant_eq Λ hΛ]
  exact precisionDeterminant_pos Λ hΛ

theorem recordedCorrelation_norm_sq_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    ‖recordedCorrelation Λ‖ ^ 2 =
      ‖precisionCorrelation Λ‖ ^ 2 / precisionDeterminant Λ ^ 2 := by
  rw [recordedCorrelation_eq_precision Λ hΛ]
  simp only [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    div_pow, sq_abs]

/-- The exact Schur variance equals the reciprocal Alice precision. -/
theorem schurVariance_eq_inv_alicePrecision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    schurVariance Λ = 1 / alicePrecision Λ := by
  unfold schurVariance
  rw [aliceVariance_eq_precision Λ hΛ, bobVariance_eq_precision Λ hΛ,
    recordedCorrelation_norm_sq_eq_precision Λ hΛ]
  have hp := precisionDeterminant_eq Λ hΛ
  field_simp [(alicePrecision_pos Λ hΛ).ne', (precisionDeterminant_pos Λ hΛ).ne']
  nlinarith

/-- The complex conditional shift retains the original conjugation convention. -/
theorem conditionalShift_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ) =
      precisionCorrelation Λ / (alicePrecision Λ : ℂ) := by
  rw [recordedCorrelation_eq_precision Λ hΛ, bobVariance_eq_precision Λ hΛ]
  simp only [map_div₀, starRingEnd_self_apply, Complex.conj_ofReal, Complex.ofReal_div]
  have ha : (alicePrecision Λ : ℂ) ≠ 0 := by exact_mod_cast (alicePrecision_pos Λ hΛ).ne'
  have hd : (precisionDeterminant Λ : ℂ) ≠ 0 := by
    exact_mod_cast (precisionDeterminant_pos Λ hΛ).ne'
  field_simp [ha, hd]

/-- The two Gaussian-factor normalizations combine to the exact precision determinant. -/
theorem inv_bobVariance_mul_schurVariance (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 / (bobVariance Λ * schurVariance Λ) = precisionDeterminant Λ := by
  rw [bobVariance_eq_precision Λ hΛ, schurVariance_eq_inv_alicePrecision Λ hΛ]
  field_simp [(alicePrecision_pos Λ hΛ).ne', (precisionDeterminant_pos Λ hΛ).ne']

end CVQKD.Components
