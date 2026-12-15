import CVQKD.Components.CovarianceAlgebra
import CVQKD.Components.Parameters
import CVQKD.Operator.Domain
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Exact scalar physicality and finite-domain bounds for the fixed parameter
expressions. Identification with actual moments or operator spectra is separate. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
open Matrix
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Resolution CVQKD.Operator

theorem quantumA_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 1 ≤ quantumA Λ := by
  have h := aliceVariance_one_le Λ hΛ
  unfold quantumA
  linarith

theorem quantumB_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 1 ≤ quantumB Λ := by
  have h := bobVariance_one_le Λ hΛ
  unfold quantumB
  linarith

/-- The two exact correlation bounds give the full scalar physicality inequality. -/
theorem correlationAmplitude_sq_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    correlationAmplitude Λ ^ 2 ≤
      quantumA Λ * quantumB Λ - 1 - |quantumA Λ - quantumB Λ| := by
  by_cases h : quantumA Λ ≤ quantumB Λ
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hc := recordedCorrelation_sq_le_alice_excess Λ hΛ
    unfold quantumA quantumB correlationAmplitude
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    have hc := recordedCorrelation_sq_le_bob_excess Λ hΛ
    unfold quantumA quantumB correlationAmplitude
    nlinarith

/-- A quantitative lower bound for the fixed square-root expression. -/
theorem spectralDiscriminant_lower (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    2 + |quantumA Λ - quantumB Λ| ≤ spectralDiscriminant Λ := by
  have hc := correlationAmplitude_sq_le Λ hΛ
  have hs := sq_abs (quantumA Λ - quantumB Λ)
  have hr : (2 + |quantumA Λ - quantumB Λ|) ^ 2 ≤
      (quantumA Λ + quantumB Λ) ^ 2 - 4 * correlationAmplitude Λ ^ 2 := by
    nlinarith
  have h := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq (by positivity)] at h
  exact h

theorem symplecticFirst_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ symplecticFirst Λ := by
  have h := spectralDiscriminant_lower Λ hΛ
  have ha := neg_le_abs (quantumA Λ - quantumB Λ)
  unfold symplecticFirst
  linarith

theorem symplecticSecond_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ symplecticSecond Λ := by
  have h := spectralDiscriminant_lower Λ hΛ
  have ha := le_abs_self (quantumA Λ - quantumB Λ)
  unfold symplecticSecond
  linarith

/-- The actual fixed Schur expression stays at least one, without dividing by
its excess or requiring a nonzero correlation. -/
theorem schurVariance_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ aliceVariance Λ - ‖recordedCorrelation Λ‖ ^ 2 / bobVariance Λ := by
  have hb : 0 < bobVariance Λ := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hc := (div_le_iff₀ hb).mpr (recordedCorrelation_sq_le_alice_excess Λ hΛ)
  linarith

theorem schurVariance_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    0 < aliceVariance Λ - ‖recordedCorrelation Λ‖ ^ 2 / bobVariance Λ :=
  lt_of_lt_of_le zero_lt_one (schurVariance_one_le Λ hΛ)

theorem symplecticConditional_eq_schur (Λ : ParameterMatrix) :
    symplecticConditional Λ =
      2 * (aliceVariance Λ - ‖recordedCorrelation Λ‖ ^ 2 / bobVariance Λ) - 1 := by
  unfold symplecticConditional quantumA quantumB correlationAmplitude
  rw [sub_add_cancel]
  ring

theorem symplecticConditional_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ symplecticConditional Λ := by
  rw [symplecticConditional_eq_schur]
  have h := schurVariance_one_le Λ hΛ
  linarith

/-- Each unconditioned scalar is bounded by its own quadrature parameter. -/
theorem spectralDiscriminant_upper (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    spectralDiscriminant Λ ≤ quantumA Λ + quantumB Λ := by
  have ha := quantumA_one_le Λ hΛ
  have hb := quantumB_one_le Λ hΛ
  unfold spectralDiscriminant
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg (correlationAmplitude Λ)]

theorem symplecticFirst_le_quantumA (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    symplecticFirst Λ ≤ quantumA Λ := by
  have h := spectralDiscriminant_upper Λ hΛ
  unfold symplecticFirst
  linarith

theorem symplecticSecond_le_quantumB (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    symplecticSecond Λ ≤ quantumB Λ := by
  have h := spectralDiscriminant_upper Λ hΛ
  unfold symplecticSecond
  linarith

theorem symplecticConditional_le_quantumA (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    symplecticConditional Λ ≤ quantumA Λ := by
  have hb := quantumB_one_le Λ hΛ
  have h : 0 ≤ correlationAmplitude Λ ^ 2 / (quantumB Λ + 1) :=
    div_nonneg (sq_nonneg _) (by linarith)
  unfold symplecticConditional
  linarith

/-- Membership itself forces a nonnegative truncation parameter. -/
theorem truncatedDomain_eta_nonneg (Λ : ParameterMatrix) {η : ℝ}
    (hΛ : Λ ∈ truncatedDomain η) : 0 ≤ η := by
  have hleft := (Complex.nonneg_iff.mp
    ((posSemidef_self_mul_conjTranspose Λ).diag_nonneg (i := 0))).1
  have hright := (Complex.nonneg_iff.mp (hΛ.diag_nonneg (i := 0))).1
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
    mul_one, Complex.sub_re, Complex.ofReal_re] at hright
  linarith

private theorem real_algebraMap_matrix (r : ℝ) :
    algebraMap ℝ ParameterMatrix r = (r : ℂ) • (1 : ParameterMatrix) := by
  rw [Matrix.algebraMap_eq_diagonal, smul_one_eq_diagonal]
  rfl

section OperatorOrder
open scoped Matrix.Norms.L2Operator

/-- The same exact truncated-domain condition holds after adjoint, including
at η=0 and for singular parameters. -/
theorem conjTranspose_mem_truncatedDomain (Λ : ParameterMatrix) {η : ℝ}
    (hΛ : Λ ∈ truncatedDomain η) : Λ.conjTranspose ∈ truncatedDomain η := by
  have hη := truncatedDomain_eta_nonneg Λ hΛ
  have hlo : Λ * star Λ ≤ algebraMap ℝ ParameterMatrix η := by
    rw [real_algebraMap_matrix]
    exact hΛ
  have hn : ‖Λ * star Λ‖ ≤ η :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ hη
      (posSemidef_self_mul_conjTranspose Λ).nonneg).mpr hlo
  have hni : ‖star Λ * Λ‖ ≤ η := by
    rwa [CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star]
  have hi := (CStarAlgebra.norm_le_iff_le_algebraMap _ hη
    (posSemidef_conjTranspose_mul_self Λ).nonneg).mp hni
  simpa only [real_algebraMap_matrix, Matrix.star_eq_conjTranspose,
    Matrix.le_iff, truncatedDomain, Set.mem_ofPred_eq, conjTranspose_conjTranspose] using hi

/-- The exact matrix upper bound for the left covariance on the original domain. -/
theorem leftCovariance_le_scalar (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    leftCovariance Λ ≤ ((1 / (1 - η) : ℝ) : ℂ) • (1 : ParameterMatrix) := by
  have hd : (((1 - η : ℝ) : ℂ) • (1 : ParameterMatrix)).PosDef :=
    Matrix.PosDef.one.smul (show (0 : ℂ) < ((1 - η : ℝ) : ℂ) by
      exact_mod_cast sub_pos.mpr hη)
  have hlo : (((1 - η : ℝ) : ℂ) • (1 : ParameterMatrix)) ≤
      1 - Λ * Λ.conjTranspose := by
    change ((1 - Λ * Λ.conjTranspose) -
      (((1 - η : ℝ) : ℂ) • (1 : ParameterMatrix))).PosSemidef
    change ((η : ℂ) • (1 : ParameterMatrix) - Λ * Λ.conjTranspose).PosSemidef at hΛ
    convert hΛ using 1
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have hi := CStarAlgebra.ringInverse_le_ringInverse hlo hd.isStrictlyPositive
  rw [← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse] at hi
  have hinv : ((((1 - η : ℝ) : ℂ) • (1 : ParameterMatrix))⁻¹) =
      ((1 / (1 - η) : ℝ) : ℂ) • (1 : ParameterMatrix) := by
    let : Invertible (((1 - η : ℝ) : ℂ)) :=
      invertibleOfNonzero (by exact_mod_cast (sub_pos.mpr hη).ne')
    rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one]
    simp only [one_div, Complex.ofReal_inv]
  rw [hinv] at hi
  exact hi

/-- The dual covariance obeys the same bound without an additional premise. -/
theorem rightCovariance_le_scalar (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    rightCovariance Λ ≤ ((1 / (1 - η) : ℝ) : ℂ) • (1 : ParameterMatrix) := by
  have h := leftCovariance_le_scalar Λ.conjTranspose hη
    (conjTranspose_mem_truncatedDomain Λ hΛ)
  simpa only [leftCovariance, rightCovariance, conjTranspose_conjTranspose] using h

end OperatorOrder

theorem aliceVariance_le_truncation (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    aliceVariance Λ ≤ 1 / (1 - η) := by
  have hp : (((1 / (1 - η) : ℝ) : ℂ) • (1 : ParameterMatrix) -
      leftCovariance Λ).PosSemidef := leftCovariance_le_scalar Λ hη hΛ
  have h := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 0))).1
  simpa only [aliceVariance, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, sub_nonneg] using h

theorem bobVariance_le_truncation (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    bobVariance Λ ≤ 1 / (1 - η) := by
  have hp : (((1 / (1 - η) : ℝ) : ℂ) • (1 : ParameterMatrix) -
      rightCovariance Λ).PosSemidef := rightCovariance_le_scalar Λ hη hΛ
  have h := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 0))).1
  simpa only [bobVariance, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, sub_nonneg] using h

private theorem quantum_truncation_identity {η : ℝ} (hη : η < 1) :
    2 * (1 / (1 - η)) - 1 = (1 + η) / (1 - η) := by
  field_simp [(sub_pos.mpr hη).ne']
  ring

theorem quantumA_le_truncation (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    quantumA Λ ≤ (1 + η) / (1 - η) := by
  rw [← quantum_truncation_identity hη]
  have h := aliceVariance_le_truncation Λ hη hΛ
  unfold quantumA
  linarith

theorem quantumB_le_truncation (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    quantumB Λ ≤ (1 + η) / (1 - η) := by
  rw [← quantum_truncation_identity hη]
  have h := bobVariance_le_truncation Λ hη hΛ
  unfold quantumB
  linarith

theorem symplecticFirst_le_truncation (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    symplecticFirst Λ ≤ (1 + η) / (1 - η) :=
  (symplecticFirst_le_quantumA Λ (truncatedDomain_subset_matrixBall hη hΛ)).trans
    (quantumA_le_truncation Λ hη hΛ)

theorem symplecticSecond_le_truncation (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    symplecticSecond Λ ≤ (1 + η) / (1 - η) :=
  (symplecticSecond_le_quantumB Λ (truncatedDomain_subset_matrixBall hη hΛ)).trans
    (quantumB_le_truncation Λ hη hΛ)

theorem symplecticConditional_le_truncation (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    symplecticConditional Λ ≤ (1 + η) / (1 - η) :=
  (symplecticConditional_le_quantumA Λ (truncatedDomain_subset_matrixBall hη hΛ)).trans
    (quantumA_le_truncation Λ hη hΛ)

/-- The scalar thermal-ratio transform preserves the closed lower endpoint,
so pure factors with ratio zero are included. -/
theorem thermalRatio_mem_Icc {ν η : ℝ} (hη : η < 1) (hν : 1 ≤ ν)
    (hupper : ν ≤ (1 + η) / (1 - η)) : thermalRatio ν ∈ Set.Icc 0 η := by
  have hden : 0 < ν + 1 := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hν) hden.le
  · apply (div_le_iff₀ hden).mpr
    have h := (le_div_iff₀ (sub_pos.mpr hη)).mp hupper
    nlinarith

theorem thermalRatio_symplecticFirst_mem_Icc (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    thermalRatio (symplecticFirst Λ) ∈ Set.Icc 0 η :=
  thermalRatio_mem_Icc hη
    (symplecticFirst_one_le Λ (truncatedDomain_subset_matrixBall hη hΛ))
    (symplecticFirst_le_truncation Λ hη hΛ)

theorem thermalRatio_symplecticSecond_mem_Icc (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    thermalRatio (symplecticSecond Λ) ∈ Set.Icc 0 η :=
  thermalRatio_mem_Icc hη
    (symplecticSecond_one_le Λ (truncatedDomain_subset_matrixBall hη hΛ))
    (symplecticSecond_le_truncation Λ hη hΛ)

theorem thermalRatio_symplecticConditional_mem_Icc (Λ : ParameterMatrix) {η : ℝ}
    (hη : η < 1) (hΛ : Λ ∈ truncatedDomain η) :
    thermalRatio (symplecticConditional Λ) ∈ Set.Icc 0 η :=
  thermalRatio_mem_Icc hη
    (symplecticConditional_one_le Λ (truncatedDomain_subset_matrixBall hη hΛ))
    (symplecticConditional_le_truncation Λ hη hΛ)

end CVQKD.Components
