import CVQKD.Components.OneCopyConditional
import CVQKD.Components.OneModeDisplacedThermal

/-! Identification of the actual one-copy conditional Alice operator from its
full coherent kernel. The covariance and recorded-correlation conventions are
the existing ones; the Bob record enters physically as conjugate(y). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def conditionalRatio (Λ : ParameterMatrix) : ℝ := 1 - 1 / schurVariance Λ

def conditionalDisplacement (Λ : ParameterMatrix) (y : Outcome 1) : ℂ :=
  conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ) * y 0

theorem conditionalRatio_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 ≤ conditionalRatio Λ := by
  unfold conditionalRatio
  exact sub_nonneg.mpr ((div_le_one (schurVariance_pos Λ hΛ)).mpr (schurVariance_one_le Λ hΛ))

theorem conditionalRatio_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : conditionalRatio Λ < 1 := by
  unfold conditionalRatio
  exact sub_lt_self _ (div_pos (by norm_num : (0 : ℝ) < 1) (schurVariance_pos Λ hΛ))

theorem conditionalRatio_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : conditionalRatio Λ = 1 - alicePrecision Λ := by
  rw [conditionalRatio, schurVariance_eq_inv_alicePrecision Λ hΛ]
  simp

theorem conditionalDisplacement_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    conditionalDisplacement Λ y = precisionCorrelation Λ / (alicePrecision Λ : ℂ) * y 0 := by
  rw [conditionalDisplacement, conditionalShift_eq_precision Λ hΛ]

theorem bobNormalization_inverse (Λ : ParameterMatrix) (y : Outcome 1) :
    (Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ =
      bobVariance Λ * Real.exp (‖y‖ ^ 2 / bobVariance Λ) := by
  simp only [gaussianDensity, pow_one, mul_inv_rev, inv_inv, ← Real.exp_neg, neg_div, neg_neg]
  field_simp [Real.pi_ne_zero]

private theorem actualConditional_exponent (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y α β : Outcome 1) :
    (((‖y‖ ^ 2 / bobVariance Λ : ℝ) : ℂ) +
      (-((‖packOneCopyAB α (conjugateOneCopyOutcome y)‖ ^ 2 +
          ‖packOneCopyAB β (conjugateOneCopyOutcome y)‖ ^ 2 : ℝ) : ℂ) / 2 +
        ((1 - alicePrecision Λ : ℝ) : ℂ) * conj (α 0) * β 0 +
        ((1 - bobPrecision Λ : ℝ) : ℂ) * y 0 * conj (y 0) +
        precisionCorrelation Λ * conj (α 0) * y 0 +
        conj (precisionCorrelation Λ) * β 0 * conj (y 0))) =
      -((‖α 0‖ ^ 2 + ‖β 0‖ ^ 2 : ℝ) : ℂ) / 2 +
        (conditionalRatio Λ : ℂ) * conj (α 0) * β 0 +
        ((1 - conditionalRatio Λ : ℝ) : ℂ) *
          (conj (α 0) * conditionalDisplacement Λ y + conj (conditionalDisplacement Λ y) * β 0) -
        ((1 - conditionalRatio Λ : ℝ) : ℂ) * ((‖conditionalDisplacement Λ y‖ ^ 2 : ℝ) : ℂ) := by
  rw [conditionalRatio_eq_precision Λ hΛ, conditionalDisplacement_eq_precision Λ hΛ y,
    bobVariance_eq_precision Λ hΛ, oneCopyAlice_norm_sq y]
  simp only [oneCopyAB_norm_sq, packOneCopyAB_zero, packOneCopyAB_one,
    conjugateOneCopyOutcome_apply, Complex.norm_conj]
  simp only [Complex.ofReal_div, Complex.ofReal_add, oneMode_norm_sq_cast,
    map_div₀, map_mul, Complex.conj_ofReal]
  push_cast
  have ha : (alicePrecision Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (alicePrecision_pos Λ hΛ).ne'
  have hd : (precisionDeterminant Λ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (precisionDeterminant_pos Λ hΛ).ne'
  have he : (precisionDeterminant Λ : ℂ) =
      (alicePrecision Λ : ℂ) * (bobPrecision Λ : ℂ) -
        precisionCorrelation Λ * conj (precisionCorrelation Λ) := by
    rw [← oneMode_norm_sq_cast]
    exact_mod_cast (precisionDeterminant_eq Λ hΛ).symm
  field_simp [ha, hd]
  rw [he]
  ring

/-- The actual conditional Alice kernel, with every off-diagonal argument retained. -/
theorem actualAliceGivenBob_kernel (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y α β : Outcome 1) :
    inner ℂ (opticalCoherent α) (operator (actualAliceGivenBob Λ y) (opticalCoherent β)) =
      displacedThermalKernel (conditionalRatio Λ) (conditionalDisplacement Λ y) (α 0) (β 0) := by
  rw [actualAliceGivenBob_kernel_from_AB Λ hΛ]
  have hn : ((Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ : ℂ) =
      (bobVariance Λ : ℂ) * Complex.exp (((‖y‖ ^ 2 / bobVariance Λ : ℝ) : ℂ)) := by
    have h := congrArg Complex.ofReal (bobNormalization_inverse Λ y)
    simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_exp] using h
  rw [hn, actualABKernel]
  simp only [packOneCopyAB_zero, packOneCopyAB_one, conjugateOneCopyOutcome_apply,
    starRingEnd_self_apply]
  rw [mul_mul_mul_comm, ← Complex.exp_add, actualConditional_exponent Λ hΛ y α β]
  have hc : (bobVariance Λ : ℂ) * (precisionDeterminant Λ : ℂ) =
      ((1 - conditionalRatio Λ : ℝ) : ℂ) := by
    rw [conditionalRatio_eq_precision Λ hΛ, bobVariance_eq_precision Λ hΛ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (precisionDeterminant_pos Λ hΛ).ne']
    ring
  rw [hc]
  rfl

/-- Full operator identity, proved from the actual off-diagonal kernel and optical totality. -/
theorem actualAliceGivenBob_eq_displacedThermal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    actualAliceGivenBob Λ y =
      displacedThermalOperator (conditionalRatio Λ) (conditionalDisplacement Λ y) := by
  apply operator_injective
  apply operator_eq_of_opticalKernel_eq
  intro α β
  rw [actualAliceGivenBob_kernel Λ hΛ]
  have h := displacedThermalOperator_kernel (conditionalRatio_nonneg Λ hΛ)
    (conditionalRatio_lt_one Λ hΛ) (conditionalDisplacement Λ y) (α 0) (β 0)
  simpa only [oneModeCoherent, oneModeAmplitude_eq] using h.symm

end CVQKD.Components
