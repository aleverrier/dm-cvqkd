import CVQKD.Components.ParameterBounds
import CVQKD.Components.PrecisionAlgebra
import CVQKD.Components.SqueezedThermal

/-! Exact algebra for the prescribed, unsorted symplectic parameters.
No division by correlation, squeezing, a thermal ratio or a spectral gap. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock

def unconditionalFirstRatio (Λ : ParameterMatrix) : ℝ := thermalRatio (symplecticFirst Λ)
def unconditionalSecondRatio (Λ : ParameterMatrix) : ℝ := thermalRatio (symplecticSecond Λ)
def squeezingDenominator (Λ : ParameterMatrix) : ℝ :=
  quantumA Λ + quantumB Λ + spectralDiscriminant Λ
def unconditionalSqueezing (Λ : ParameterMatrix) : ℂ :=
  4 * conj (recordedCorrelation Λ) / (squeezingDenominator Λ : ℂ)
def covarianceDeterminant (Λ : ParameterMatrix) : ℝ :=
  aliceVariance Λ * bobVariance Λ - ‖recordedCorrelation Λ‖ ^ 2
def thermalParameterProduct (Λ : ParameterMatrix) : ℝ :=
  (symplecticFirst Λ + 1) * (symplecticSecond Λ + 1)

theorem unconditionalFirstRatio_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 ≤ unconditionalFirstRatio Λ := by
  have h := symplecticFirst_one_le Λ hΛ
  exact div_nonneg (by linarith) (by linarith)

theorem unconditionalFirstRatio_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : unconditionalFirstRatio Λ < 1 := by
  have h := symplecticFirst_one_le Λ hΛ
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem unconditionalSecondRatio_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 ≤ unconditionalSecondRatio Λ := by
  have h := symplecticSecond_one_le Λ hΛ
  exact div_nonneg (by linarith) (by linarith)

theorem unconditionalSecondRatio_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : unconditionalSecondRatio Λ < 1 := by
  have h := symplecticSecond_one_le Λ hΛ
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem spectralDiscriminant_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < spectralDiscriminant Λ := by
  have h := spectralDiscriminant_lower Λ hΛ
  linarith [abs_nonneg (quantumA Λ - quantumB Λ)]

theorem spectralDiscriminant_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    spectralDiscriminant Λ ^ 2 =
      (quantumA Λ + quantumB Λ) ^ 2 - 16 * ‖recordedCorrelation Λ‖ ^ 2 := by
  have hc := correlationAmplitude_sq_le Λ hΛ
  have hnon : 0 ≤ (quantumA Λ + quantumB Λ) ^ 2 - 4 * correlationAmplitude Λ ^ 2 := by
    nlinarith [sq_nonneg (quantumA Λ - quantumB Λ), abs_nonneg (quantumA Λ - quantumB Λ)]
  rw [spectralDiscriminant, Real.sq_sqrt hnon]
  unfold correlationAmplitude
  ring

theorem squeezingDenominator_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < squeezingDenominator Λ := by
  have ha := quantumA_one_le Λ hΛ
  have hb := quantumB_one_le Λ hΛ
  have hd := spectralDiscriminant_pos Λ hΛ
  unfold squeezingDenominator
  linarith

theorem unconditionalSqueezing_norm_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    ‖unconditionalSqueezing Λ‖ ^ 2 =
      (quantumA Λ + quantumB Λ - spectralDiscriminant Λ) / squeezingDenominator Λ := by
  have ht := (squeezingDenominator_pos Λ hΛ).ne'
  have hd := spectralDiscriminant_sq Λ hΛ
  unfold unconditionalSqueezing
  norm_num only [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  field_simp [ht]
  unfold squeezingDenominator
  nlinarith

theorem unconditionalSqueezing_norm_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : ‖unconditionalSqueezing Λ‖ < 1 := by
  have ht := squeezingDenominator_pos Λ hΛ
  have hd := spectralDiscriminant_pos Λ hΛ
  have hsq : ‖unconditionalSqueezing Λ‖ ^ 2 < 1 := by
    rw [unconditionalSqueezing_norm_sq Λ hΛ]
    apply (div_lt_one ht).mpr
    unfold squeezingDenominator
    linarith
  nlinarith [norm_nonneg (unconditionalSqueezing Λ)]

theorem symplecticFirst_add_second (Λ : ParameterMatrix) :
    symplecticFirst Λ + symplecticSecond Λ = spectralDiscriminant Λ := by
  unfold symplecticFirst symplecticSecond
  ring

theorem symplecticFirst_sub_second (Λ : ParameterMatrix) :
    symplecticFirst Λ - symplecticSecond Λ = quantumA Λ - quantumB Λ := by
  unfold symplecticFirst symplecticSecond
  ring

theorem symplecticFirst_mul_second (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    symplecticFirst Λ * symplecticSecond Λ =
      quantumA Λ * quantumB Λ - 4 * ‖recordedCorrelation Λ‖ ^ 2 := by
  have h := spectralDiscriminant_sq Λ hΛ
  unfold symplecticFirst symplecticSecond
  nlinarith

theorem covarianceDeterminant_eq_inv_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : covarianceDeterminant Λ =
      1 / precisionDeterminant Λ := by
  unfold covarianceDeterminant
  rw [aliceVariance_eq_precision Λ hΛ, bobVariance_eq_precision Λ hΛ,
    recordedCorrelation_norm_sq_eq_precision Λ hΛ]
  have h := precisionDeterminant_eq Λ hΛ
  field_simp [(precisionDeterminant_pos Λ hΛ).ne']
  nlinarith

theorem covarianceDeterminant_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < covarianceDeterminant Λ := by
  rw [covarianceDeterminant_eq_inv_precision Λ hΛ]
  exact one_div_pos.mpr (precisionDeterminant_pos Λ hΛ)

theorem thermalParameterProduct_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < thermalParameterProduct Λ := by
  have h₁ := symplecticFirst_one_le Λ hΛ
  have h₂ := symplecticSecond_one_le Λ hΛ
  exact mul_pos (by linarith) (by linarith)

theorem covarianceDeterminant_parameterProduct (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    4 * covarianceDeterminant Λ = thermalParameterProduct Λ +
      quantumA Λ + quantumB Λ - spectralDiscriminant Λ := by
  have hp := symplecticFirst_mul_second Λ hΛ
  have hs := symplecticFirst_add_second Λ
  unfold covarianceDeterminant quantumA quantumB at *
  unfold thermalParameterProduct
  nlinarith

theorem covarianceDeterminant_sub_bob (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    4 * (covarianceDeterminant Λ - bobVariance Λ) =
      (symplecticFirst Λ - 1) * (symplecticSecond Λ + 1) := by
  have hp := symplecticFirst_mul_second Λ hΛ
  have hs := symplecticFirst_sub_second Λ
  unfold covarianceDeterminant quantumA quantumB at *
  nlinarith

theorem covarianceDeterminant_sub_alice (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    4 * (covarianceDeterminant Λ - aliceVariance Λ) =
      (symplecticSecond Λ - 1) * (symplecticFirst Λ + 1) := by
  have hp := symplecticFirst_mul_second Λ hΛ
  have hs := symplecticFirst_sub_second Λ
  unfold covarianceDeterminant quantumA quantumB at *
  nlinarith

theorem one_sub_unconditionalSqueezing_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 - ‖unconditionalSqueezing Λ‖ ^ 2 =
      2 * spectralDiscriminant Λ / squeezingDenominator Λ := by
  rw [unconditionalSqueezing_norm_sq Λ hΛ]
  field_simp [(squeezingDenominator_pos Λ hΛ).ne']
  unfold squeezingDenominator
  ring

theorem unconditionalSqueezing_gap_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    0 < 1 - ‖unconditionalSqueezing Λ‖ ^ 2 := by
  rw [one_sub_unconditionalSqueezing_sq Λ hΛ]
  exact div_pos (mul_pos (by norm_num) (spectralDiscriminant_pos Λ hΛ))
    (squeezingDenominator_pos Λ hΛ)

theorem thermalParameterProduct_one_sub_ratios (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    thermalParameterProduct Λ * (1 - unconditionalFirstRatio Λ * unconditionalSecondRatio Λ) =
      2 * spectralDiscriminant Λ := by
  have h₁ : symplecticFirst Λ + 1 ≠ 0 := by linarith [symplecticFirst_one_le Λ hΛ]
  have h₂ : symplecticSecond Λ + 1 ≠ 0 := by linarith [symplecticSecond_one_le Λ hΛ]
  rw [← symplecticFirst_add_second]
  unfold thermalParameterProduct unconditionalFirstRatio unconditionalSecondRatio thermalRatio
  field_simp [h₁, h₂]
  ring

theorem thermalRatios_prefactor (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (1 - unconditionalFirstRatio Λ) * (1 - unconditionalSecondRatio Λ) =
      4 / thermalParameterProduct Λ := by
  have h₁ : symplecticFirst Λ + 1 ≠ 0 := by linarith [symplecticFirst_one_le Λ hΛ]
  have h₂ : symplecticSecond Λ + 1 ≠ 0 := by linarith [symplecticSecond_one_le Λ hΛ]
  unfold thermalParameterProduct unconditionalFirstRatio unconditionalSecondRatio thermalRatio
  field_simp [h₁, h₂]
  ring

theorem thermalFirstRatio_parameterProduct (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    unconditionalFirstRatio Λ * thermalParameterProduct Λ =
      4 * (covarianceDeterminant Λ - bobVariance Λ) := by
  rw [covarianceDeterminant_sub_bob Λ hΛ]
  unfold unconditionalFirstRatio thermalRatio thermalParameterProduct
  field_simp [show symplecticFirst Λ + 1 ≠ 0 by linarith [symplecticFirst_one_le Λ hΛ]]

theorem thermalSecondRatio_parameterProduct (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    unconditionalSecondRatio Λ * thermalParameterProduct Λ =
      4 * (covarianceDeterminant Λ - aliceVariance Λ) := by
  rw [covarianceDeterminant_sub_alice Λ hΛ]
  unfold unconditionalSecondRatio thermalRatio thermalParameterProduct
  field_simp [show symplecticSecond Λ + 1 ≠ 0 by linarith [symplecticSecond_one_le Λ hΛ]]

theorem thermalParameterProduct_squeezedGap (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    thermalParameterProduct Λ * squeezedThermalGap (unconditionalFirstRatio Λ)
      (unconditionalSecondRatio Λ) (unconditionalSqueezing Λ) =
      4 * covarianceDeterminant Λ * (1 - ‖unconditionalSqueezing Λ‖ ^ 2) := by
  have hk := (eq_div_iff (squeezingDenominator_pos Λ hΛ).ne').mp
    (unconditionalSqueezing_norm_sq Λ hΛ)
  have hc : 2 * spectralDiscriminant Λ * ‖unconditionalSqueezing Λ‖ ^ 2 =
      (quantumA Λ + quantumB Λ - spectralDiscriminant Λ) *
        (1 - ‖unconditionalSqueezing Λ‖ ^ 2) := by
    unfold squeezingDenominator at hk
    nlinarith
  calc
    _ = thermalParameterProduct Λ * (1 - ‖unconditionalSqueezing Λ‖ ^ 2) +
        ‖unconditionalSqueezing Λ‖ ^ 2 *
          (thermalParameterProduct Λ * (1 - unconditionalFirstRatio Λ * unconditionalSecondRatio Λ)) := by
      unfold squeezedThermalGap
      ring
    _ = (thermalParameterProduct Λ + quantumA Λ + quantumB Λ - spectralDiscriminant Λ) *
        (1 - ‖unconditionalSqueezing Λ‖ ^ 2) := by
      rw [thermalParameterProduct_one_sub_ratios Λ hΛ, mul_comm _ (2 * spectralDiscriminant Λ), hc]
      ring
    _ = _ := by rw [← covarianceDeterminant_parameterProduct Λ hΛ]

theorem unconditional_thermalGap_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    0 < squeezedThermalGap (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) :=
  squeezedThermalGap_pos (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
    (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ)
    (unconditionalSqueezing_norm_lt_one Λ hΛ)

theorem unconditional_scale_div_thermalGap (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (1 - ‖unconditionalSqueezing Λ‖ ^ 2) /
      squeezedThermalGap (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
        (unconditionalSqueezing Λ) = thermalParameterProduct Λ / (4 * covarianceDeterminant Λ) := by
  apply (div_eq_div_iff (unconditional_thermalGap_pos Λ hΛ).ne'
    (mul_pos (by norm_num) (covarianceDeterminant_pos Λ hΛ)).ne').mpr
  nlinarith [thermalParameterProduct_squeezedGap Λ hΛ]

theorem unconditionalSqueezing_discriminant (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    unconditionalSqueezing Λ * (spectralDiscriminant Λ : ℂ) =
      2 * conj (recordedCorrelation Λ) * ((1 - ‖unconditionalSqueezing Λ‖ ^ 2 : ℝ) : ℂ) := by
  rw [one_sub_unconditionalSqueezing_sq Λ hΛ, unconditionalSqueezing]
  push_cast
  ring

end CVQKD.Components
