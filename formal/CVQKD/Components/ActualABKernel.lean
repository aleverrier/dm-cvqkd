import CVQKD.Components.OneCopyCoordinates
import CVQKD.Components.OffDiagonalGaussianIntegral
import CVQKD.Components.PrecisionAlgebra
import CVQKD.Purification.PureMarginals

/-! The actual reduced one-copy AB operator and its full off-diagonal kernel.
The operator is a marginal of the original normalized full component ket;
no Gaussian spectrum or reduced-state ansatz enters its definition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def actualABMarginal (Λ : ParameterMatrix) : HermitianTC (Space (ABModes 1)) :=
  pureHonestMarginal (componentVector 1 Λ)

def componentBra (n : ℕ) (Λ : ParameterMatrix) (α : Amplitudes (ABModes n)) : CanonicalCopy n :=
  eveBra (opticalCoherent α) (componentVector n Λ)

theorem componentBra_opticalKernel (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (α ζ : Amplitudes (ABModes n)) :
    inner ℂ (opticalCoherent ζ) (componentBra n Λ α) =
      opticalGaussianAmplitude n Λ (fullAmplitude n α ζ) := by
  change inner ℂ (opticalCoherent ζ)
    ((eveKet (opticalCoherent α)).adjoint (physicalEveEquiv n (normalizedCoherent n Λ))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, eveKet_apply,
    ← physicalEveEquiv_opticalCoherent, (physicalEveEquiv n).inner_map_map,
    opticalCoherent_inner_normalizedCoherent n hn Λ hΛ]

theorem actualABMarginal_positive (Λ : ParameterMatrix) : Positive (actualABMarginal Λ) :=
  pureHonestMarginal_positive _

theorem actualABMarginal_trace (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : realTrace (actualABMarginal Λ) = 1 := by
  rw [actualABMarginal, pureHonestMarginal_trace, componentVector,
    (physicalEveEquiv 1).norm_map, normalizedCoherent_norm 1 (by omega) Λ hΛ, one_pow]

theorem actualABMarginal_kernel_integrable (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (α β : Amplitudes (ABModes 1)) :
    Integrable (fun ζ => conj (opticalGaussianAmplitude 1 Λ (fullAmplitude 1 β ζ)) *
      opticalGaussianAmplitude 1 Λ (fullAmplitude 1 α ζ)) (opticalMeasure (ABModes 1)) := by
  have hi := integrable_opticalAmplitude_inner (componentBra 1 Λ β) (componentBra 1 Λ α)
  simpa only [opticalAmplitude, componentBra_opticalKernel 1 (by omega) Λ hΛ] using hi

/-- The actual full kernel before scalar Gaussian evaluation. -/
theorem actualABMarginal_opticalIntegral (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (α β : Amplitudes (ABModes 1)) :
    inner ℂ (opticalCoherent α) (operator (actualABMarginal Λ) (opticalCoherent β)) =
      ∫ ζ, conj (opticalGaussianAmplitude 1 Λ (fullAmplitude 1 β ζ)) *
        opticalGaussianAmplitude 1 Λ (fullAmplitude 1 α ζ) ∂opticalMeasure (ABModes 1) := by
  rw [actualABMarginal, pureHonestMarginal_inner]
  have hi := integral_opticalAmplitude_inner (componentBra 1 Λ β) (componentBra 1 Λ α)
  simp only [opticalAmplitude, componentBra_opticalKernel 1 (by omega) Λ hΛ] at hi
  exact hi.symm

private def honestKernelExponent (Λ : ParameterMatrix) (α β : Amplitudes (ABModes 1)) : ℂ :=
  -((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 +
    Λ 0 0 * conj (α (0,0)) * conj (α (0,1)) + conj (Λ 0 0) * β (0,0) * β (0,1)

private theorem fullKernel_factorization (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (α β ζ : Amplitudes (ABModes 1)) :
    conj (opticalGaussianAmplitude 1 Λ (fullAmplitude 1 β ζ)) *
      opticalGaussianAmplitude 1 Λ (fullAmplitude 1 α ζ) =
    ((normalizingDeterminant Λ : ℂ) * Complex.exp (honestKernelExponent Λ α β)) *
      twoModeGaussianOffDiagonal 1 (Λ 1 1)
        (conj (Λ 0 1) * β (0,0)) (conj (Λ 1 0) * β (0,1))
        (Λ 0 1 * conj (α (0,0))) (Λ 1 0 * conj (α (0,1))) (ζ (0,0)) (ζ (0,1)) := by
  have hc : (coherentPrefactor 1 Λ : ℂ) ^ 2 = (normalizingDeterminant Λ : ℂ) := by
    exact_mod_cast (by simpa only [pow_one] using coherentPrefactor_sq 1 Λ hΛ)
  simp only [opticalGaussianAmplitude, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, fullAmplitude_norm_sq, opticalCoupling_full_one]
  rw [Complex.ofReal_exp, Complex.ofReal_exp]
  have he :
      (((-((‖β‖ ^ 2 + ‖ζ‖ ^ 2) : ℝ) / 2 : ℝ) : ℂ) +
          conj (opticalCoupling 1 Λ (fullAmplitude 1 β ζ))) +
        (((-((‖α‖ ^ 2 + ‖ζ‖ ^ 2) : ℝ) / 2 : ℝ) : ℂ) +
          opticalCoupling 1 Λ (fullAmplitude 1 α ζ)) =
      honestKernelExponent Λ α β + (-(‖ζ (0,0)‖ : ℂ) ^ 2 - (‖ζ (0,1)‖ : ℂ) ^ 2 +
        (1 : ℂ) * conj (Λ 1 1) * ζ (0,0) * ζ (0,1) +
        Λ 1 1 * conj (ζ (0,0)) * conj (ζ (0,1)) +
        (conj (Λ 0 1) * β (0,0)) * ζ (0,0) +
        (conj (Λ 1 0) * β (0,1)) * ζ (0,1) +
        (Λ 0 1 * conj (α (0,0))) * conj (ζ (0,0)) +
        (Λ 1 0 * conj (α (0,1))) * conj (ζ (0,1))) := by
    rw [honestKernelExponent, opticalCoupling_full_one, opticalCoupling_full_one,
      oneCopyAB_norm_sq ζ]
    simp only [map_add, map_mul, starRingEnd_self_apply]
    push_cast
    ring
  have he' := congrArg Complex.exp he
  simp only [Complex.exp_add] at he'
  simp only [twoModeGaussianOffDiagonal, Complex.ofReal_one]
  calc
    _ = (coherentPrefactor 1 Λ : ℂ) ^ 2 *
        (Complex.exp (((-((‖β‖ ^ 2 + ‖ζ‖ ^ 2) : ℝ) / 2 : ℝ) : ℂ)) *
          Complex.exp (conj (opticalCoupling 1 Λ (fullAmplitude 1 β ζ))) *
          (Complex.exp (((-((‖α‖ ^ 2 + ‖ζ‖ ^ 2) : ℝ) / 2 : ℝ) : ℂ)) *
            Complex.exp (opticalCoupling 1 Λ (fullAmplitude 1 α ζ)))) := by
      simp only [opticalCoupling_full_one]
      ring
    _ = _ := by
      rw [hc]
      simpa only [Complex.exp_add, mul_assoc] using
        congrArg (fun z => (normalizingDeterminant Λ : ℂ) * z) he'

def actualABKernel (Λ : ParameterMatrix) (α β : Amplitudes (ABModes 1)) : ℂ :=
  (precisionDeterminant Λ : ℂ) * Complex.exp (
    -((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 +
    ((1 - alicePrecision Λ : ℝ) : ℂ) * conj (α (0,0)) * β (0,0) +
    ((1 - bobPrecision Λ : ℝ) : ℂ) * conj (α (0,1)) * β (0,1) +
    precisionCorrelation Λ * conj (α (0,0)) * conj (α (0,1)) +
    conj (precisionCorrelation Λ) * β (0,0) * β (0,1))

private theorem evaluatedKernel_exponent (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (α β : Amplitudes (ABModes 1)) :
    honestKernelExponent Λ α β +
      ((conj (Λ 0 1) * β (0,0)) * (Λ 0 1 * conj (α (0,0))) +
        (conj (Λ 1 0) * β (0,1)) * (Λ 1 0 * conj (α (0,1))) +
        Λ 1 1 * (conj (Λ 0 1) * β (0,0)) * (conj (Λ 1 0) * β (0,1)) +
        conj (Λ 1 1) * (Λ 0 1 * conj (α (0,0))) * (Λ 1 0 * conj (α (0,1)))) /
          ((1 - ‖Λ 1 1‖ ^ 2 : ℝ) : ℂ) =
    -((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 +
      ((1 - alicePrecision Λ : ℝ) : ℂ) * conj (α (0,0)) * β (0,0) +
      ((1 - bobPrecision Λ : ℝ) : ℂ) * conj (α (0,1)) * β (0,1) +
      precisionCorrelation Λ * conj (α (0,0)) * conj (α (0,1)) +
      conj (precisionCorrelation Λ) * β (0,0) * β (0,1) := by
  unfold honestKernelExponent alicePrecision bobPrecision precisionCorrelation
  change _ + _ / (evePairGap Λ : ℂ) = _
  simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply]
  push_cast
  field_simp [(Complex.ofReal_ne_zero.mpr (evePairGap_pos Λ hΛ).ne')]
  have h01 : (‖Λ 0 1‖ : ℂ) ^ 2 = conj (Λ 0 1) * Λ 0 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h10 : (‖Λ 1 0‖ : ℂ) ^ 2 = conj (Λ 1 0) * Λ 1 0 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h01, h10]
  ring

/-- The full off-diagonal coherent kernel of the actual reduced AB operator. -/
theorem actualABMarginal_kernel (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (α β : Amplitudes (ABModes 1)) :
    inner ℂ (opticalCoherent α) (operator (actualABMarginal Λ) (opticalCoherent β)) =
      actualABKernel Λ α β := by
  have hh : ‖Λ 1 1‖ < 1 := by
    have hs := eveEntry_norm_sq_lt_one Λ hΛ
    nlinarith [norm_nonneg (Λ 1 1)]
  rw [actualABMarginal_opticalIntegral Λ hΛ]
  simp_rw [fullKernel_factorization Λ hΛ α β]
  rw [integral_const_mul]
  have hmeasure : opticalMeasure (ABModes 1) =
      ENNReal.ofReal ((Real.pi ^ 2)⁻¹) • (volume : Measure (Amplitudes (ABModes 1))) := by
    simp [opticalMeasure, ABModes]
  rw [hmeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  change ((normalizingDeterminant Λ : ℂ) * Complex.exp (honestKernelExponent Λ α β)) *
    ((((Real.pi ^ 2)⁻¹ : ℝ) : ℂ) *
      (∫ ζ : Amplitudes (ABModes 1), twoModeGaussianOffDiagonal 1 (Λ 1 1)
        (conj (Λ 0 1) * β (0,0)) (conj (Λ 1 0) * β (0,1))
        (Λ 0 1 * conj (α (0,0))) (Λ 1 0 * conj (α (0,1))) (ζ (0,0)) (ζ (0,1)))) = _
  rw [integral_oneCopyABCoordinates (fun z => twoModeGaussianOffDiagonal 1 (Λ 1 1)
    (conj (Λ 0 1) * β (0,0)) (conj (Λ 1 0) * β (0,1))
    (Λ 0 1 * conj (α (0,0))) (Λ 1 0 * conj (α (0,1))) z.1 z.2),
    integral_twoModeGaussian_offDiagonal (by norm_num : (0 : ℝ) ≤ 1) le_rfl hh]
  simp only [one_mul, Complex.ofReal_one]
  rw [actualABKernel, ← evaluatedKernel_exponent Λ hΛ α β, Complex.exp_add]
  simp only [precisionDeterminant, evePairGap]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end CVQKD.Components
