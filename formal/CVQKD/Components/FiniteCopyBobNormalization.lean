import CVQKD.Components.FiniteCopyBobTensor
import CVQKD.Components.BobLaw

/-! Bob's actual partial optical bra, its probability normalization, and both
full-space marginals. The physical Bob amplitude is conjugate(y). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
variable (n : ℕ)
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem bobDensity_eq_finiteCopyPureMarginal (Λ : ParameterMatrix) (y : Outcome n) :
    bobDensity n Λ y = (Real.pi ^ n)⁻¹ • pureEveMarginal (finiteCopyBobVector n Λ y) := by
  rw [bobDensity, pureMarginal_eq_volumeDensityIntegral]
  simp only [Fintype.card_fin, smul_smul]
  simp_rw [componentDensity_eq_retainedVector, Set.indicator_univ,
    ← finiteCopyBobVector_aliceBra n]
  rw [densityIntegral_smul (opticalPureColumns_integrable_volume (finiteCopyBobVector n Λ y))
    (Filter.Eventually.of_forall fun _ => rankOneHermitian_positive _) (by positivity)]
  congr 1
  rw [show 2 * n = n * 2 by omega, pow_mul, pow_two, mul_inv]

/-- The norm of the actual AE vector after Bob, including the heterodyne pi factor. -/
theorem finiteCopyBobVector_norm_sq (Λ : ParameterMatrix)
    (hn : 0 < n) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    ‖finiteCopyBobVector n Λ y‖ ^ 2 = Real.pi ^ n * gaussianDensity n (bobVariance Λ) y := by
  have h := bobDensity_trace n hn Λ hΛ y
  rw [bobDensity_eq_finiteCopyPureMarginal n, map_smul, pureEveMarginal_trace, smul_eq_mul] at h
  field_simp [Real.pi_ne_zero] at h
  simpa only [mul_comm] using h

def normalizedFiniteCopyBobVector (Λ : ParameterMatrix) (y : Outcome n) :
    EveSpace (Occupation (Fin n)) (CanonicalCopy n) :=
  ((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ) • finiteCopyBobVector n Λ y

theorem finiteCopyBobNormalization_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    0 < Real.pi ^ n * gaussianDensity n (bobVariance Λ) y :=
  mul_pos (pow_pos Real.pi_pos n) (gaussianDensity_strictPositive n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)

theorem finiteCopyBobNormalization_coefficient_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    ‖((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ)‖ ^ 2 =
      (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y)⁻¹ := by
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  rw [Real.sq_sqrt (finiteCopyBobNormalization_pos n Λ hΛ y).le]

theorem normalizedFiniteCopyBobVector_norm (Λ : ParameterMatrix)
    (hn : 0 < n) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    ‖normalizedFiniteCopyBobVector n Λ y‖ = 1 := by
  have hs : ‖normalizedFiniteCopyBobVector n Λ y‖ ^ 2 = 1 := by
    rw [normalizedFiniteCopyBobVector, norm_smul, mul_pow, finiteCopyBobNormalization_coefficient_sq n Λ hΛ y,
      finiteCopyBobVector_norm_sq n Λ hn hΛ y, inv_mul_cancel₀ (finiteCopyBobNormalization_pos n Λ hΛ y).ne']
  nlinarith [norm_nonneg (normalizedFiniteCopyBobVector n Λ y)]

/-- The other marginal is exactly the original Bob-conditioned Eve operator. -/
theorem normalizedFiniteCopyBobVector_eveMarginal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    pureEveMarginal (normalizedFiniteCopyBobVector n Λ y) = bobConditional n Λ y := by
  rw [normalizedFiniteCopyBobVector, pureEveMarginal_smul,
    finiteCopyBobNormalization_coefficient_sq n Λ hΛ y, bobConditional, bobDensity_eq_finiteCopyPureMarginal n,
    smul_smul, mul_inv_rev]


end CVQKD.Components
