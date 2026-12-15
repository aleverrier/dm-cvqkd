import CVQKD.Components.SqueezingParameters

/-! Every coefficient of the squeezed thermal kernel equals the actual AB
precision coefficient, with the original conjugation convention retained. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock

theorem unconditional_squeezedCoeffC (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    squeezedThermalCoeffC (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) = precisionDeterminant Λ := by
  unfold squeezedThermalCoeffC
  rw [mul_div_assoc, unconditional_scale_div_thermalGap Λ hΛ, thermalRatios_prefactor Λ hΛ,
    covarianceDeterminant_eq_inv_precision Λ hΛ]
  field_simp [(thermalParameterProduct_pos Λ hΛ).ne', (precisionDeterminant_pos Λ hΛ).ne']

theorem unconditional_squeezedCoeffA (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    squeezedThermalCoeffA (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) = 1 - alicePrecision Λ := by
  unfold squeezedThermalCoeffA
  rw [mul_div_assoc, unconditional_scale_div_thermalGap Λ hΛ, ← mul_div_assoc,
    thermalFirstRatio_parameterProduct Λ hΛ,
    covarianceDeterminant_eq_inv_precision Λ hΛ, bobVariance_eq_precision Λ hΛ]
  field_simp [(precisionDeterminant_pos Λ hΛ).ne']

theorem unconditional_squeezedCoeffB (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    squeezedThermalCoeffB (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) = 1 - bobPrecision Λ := by
  unfold squeezedThermalCoeffB
  rw [mul_div_assoc, unconditional_scale_div_thermalGap Λ hΛ, ← mul_div_assoc,
    thermalSecondRatio_parameterProduct Λ hΛ,
    covarianceDeterminant_eq_inv_precision Λ hΛ, aliceVariance_eq_precision Λ hΛ]
  field_simp [(precisionDeterminant_pos Λ hΛ).ne']

theorem unconditional_squeezedCoeffZ (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    squeezedThermalCoeffZ (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) = precisionCorrelation Λ := by
  have hp := (thermalParameterProduct_pos Λ hΛ).ne'
  have hq := (covarianceDeterminant_pos Λ hΛ).ne'
  have hk := (unconditionalSqueezing_gap_pos Λ hΛ).ne'
  have hrr : 1 - unconditionalFirstRatio Λ * unconditionalSecondRatio Λ =
      2 * spectralDiscriminant Λ / thermalParameterProduct Λ := by
    apply (eq_div_iff hp).mpr
    simpa only [mul_comm] using thermalParameterProduct_one_sub_ratios Λ hΛ
  have hgap : squeezedThermalGap (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) =
      4 * covarianceDeterminant Λ * (1 - ‖unconditionalSqueezing Λ‖ ^ 2) / thermalParameterProduct Λ := by
    apply (eq_div_iff hp).mpr
    simpa only [mul_comm] using thermalParameterProduct_squeezedGap Λ hΛ
  calc
    _ = conj (recordedCorrelation Λ) / (covarianceDeterminant Λ : ℂ) := by
      unfold squeezedThermalCoeffZ
      rw [hrr, hgap]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr hp, Complex.ofReal_ne_zero.mpr hq,
        Complex.ofReal_ne_zero.mpr hk]
      linear_combination 2 * unconditionalSqueezing_discriminant Λ hΛ
    _ = _ := by
      rw [recordedCorrelation_eq_precision Λ hΛ, covarianceDeterminant_eq_inv_precision Λ hΛ]
      simp only [map_div₀, Complex.conj_ofReal, starRingEnd_self_apply,
        Complex.ofReal_div, Complex.ofReal_one]
      field_simp [Complex.ofReal_ne_zero.mpr (precisionDeterminant_pos Λ hΛ).ne']

end CVQKD.Components
