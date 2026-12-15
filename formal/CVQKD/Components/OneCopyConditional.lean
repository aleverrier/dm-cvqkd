import CVQKD.Components.OneCopyTensor
import CVQKD.Components.BobLaw
import CVQKD.Components.ActualABKernel

/-! Bob's actual partial optical bra, its probability normalization, and both
full-space marginals. The physical Bob amplitude is conjugate(y). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem bobDensity_one_eq_pureMarginal (Λ : ParameterMatrix) (y : Outcome 1) :
    bobDensity 1 Λ y = Real.pi⁻¹ • pureEveMarginal (oneCopyBobVector Λ y) := by
  rw [bobDensity, pureMarginal_eq_volumeDensityIntegral]
  simp only [Fintype.card_fin, pow_one, smul_smul]
  simp_rw [componentDensity_eq_retainedVector, Set.indicator_univ,
    ← oneCopyBobVector_aliceBra]
  rw [densityIntegral_smul (opticalPureColumns_integrable_volume (oneCopyBobVector Λ y))
    (Filter.Eventually.of_forall fun _ => rankOneHermitian_positive _) (by positivity)]
  congr 1
  norm_num [pow_two, mul_inv]

/-- The norm of the actual AE vector after Bob, including the heterodyne pi factor. -/
theorem oneCopyBobVector_norm_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    ‖oneCopyBobVector Λ y‖ ^ 2 = Real.pi * gaussianDensity 1 (bobVariance Λ) y := by
  have h := bobDensity_trace 1 (by omega) Λ hΛ y
  rw [bobDensity_one_eq_pureMarginal, map_smul, pureEveMarginal_trace, smul_eq_mul] at h
  field_simp [Real.pi_ne_zero] at h
  nlinarith

def normalizedOneCopyBobVector (Λ : ParameterMatrix) (y : Outcome 1) :
    EveSpace (Occupation (Fin 1)) (CanonicalCopy 1) :=
  ((Real.sqrt (Real.pi * gaussianDensity 1 (bobVariance Λ) y))⁻¹ : ℂ) • oneCopyBobVector Λ y

theorem bobNormalization_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    0 < Real.pi * gaussianDensity 1 (bobVariance Λ) y :=
  mul_pos Real.pi_pos (gaussianDensity_strictPositive 1
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)

theorem bobNormalization_coefficient_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    ‖((Real.sqrt (Real.pi * gaussianDensity 1 (bobVariance Λ) y))⁻¹ : ℂ)‖ ^ 2 =
      (Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ := by
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  rw [Real.sq_sqrt (bobNormalization_pos Λ hΛ y).le]

theorem normalizedOneCopyBobVector_norm (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    ‖normalizedOneCopyBobVector Λ y‖ = 1 := by
  have hs : ‖normalizedOneCopyBobVector Λ y‖ ^ 2 = 1 := by
    rw [normalizedOneCopyBobVector, norm_smul, mul_pow, bobNormalization_coefficient_sq Λ hΛ y,
      oneCopyBobVector_norm_sq Λ hΛ y, inv_mul_cancel₀ (bobNormalization_pos Λ hΛ y).ne']
  nlinarith [norm_nonneg (normalizedOneCopyBobVector Λ y)]

/-- The other marginal is exactly the original Bob-conditioned Eve operator. -/
theorem normalizedOneCopyBobVector_eveMarginal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    pureEveMarginal (normalizedOneCopyBobVector Λ y) = bobConditional 1 Λ y := by
  rw [normalizedOneCopyBobVector, pureEveMarginal_smul,
    bobNormalization_coefficient_sq Λ hΛ y, bobConditional, bobDensity_one_eq_pureMarginal,
    smul_smul, mul_inv_rev]

def actualAliceGivenBob (Λ : ParameterMatrix) (y : Outcome 1) : HermitianTC (Space (Fin 1)) :=
  pureHonestMarginal (normalizedOneCopyBobVector Λ y)

theorem actualAliceGivenBob_positive (Λ : ParameterMatrix) (y : Outcome 1) :
    Positive (actualAliceGivenBob Λ y) := pureHonestMarginal_positive _

theorem actualAliceGivenBob_trace (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    realTrace (actualAliceGivenBob Λ y) = 1 := by
  rw [actualAliceGivenBob, pureHonestMarginal_trace, normalizedOneCopyBobVector_norm Λ hΛ y,
    one_pow]

/-- Full conditional kernel obtained by partial optical bras of the actual pure vector. -/
theorem actualAliceGivenBob_kernel_from_AB (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y α β : Outcome 1) :
    inner ℂ (opticalCoherent α) (operator (actualAliceGivenBob Λ y) (opticalCoherent β)) =
      ((Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ : ℂ) *
        actualABKernel Λ (packOneCopyAB α (conjugateOneCopyOutcome y))
          (packOneCopyAB β (conjugateOneCopyOutcome y)) := by
  rw [actualAliceGivenBob, pureHonestMarginal_inner, normalizedOneCopyBobVector]
  simp only [map_smul, inner_smul_left, inner_smul_right]
  rw [← actualABMarginal_kernel Λ hΛ, actualABMarginal, pureHonestMarginal_inner]
  simp only [componentVector, oneCopyBobVector, oneCopy_sequential_bra]
  have hc : (((Real.sqrt (Real.pi * gaussianDensity 1 (bobVariance Λ) y))⁻¹ : ℂ) *
      conj ((Real.sqrt (Real.pi * gaussianDensity 1 (bobVariance Λ) y))⁻¹ : ℂ)) =
      ((Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, bobNormalization_coefficient_sq Λ hΛ y]
    push_cast
    rfl
  rw [← mul_assoc, hc]

end CVQKD.Components
