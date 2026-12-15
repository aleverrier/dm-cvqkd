import CVQKD.Resolution.AutomorphismCalculus
import CVQKD.Resolution.MatrixBallMass
import CVQKD.Resolution.KernelBound
import Mathlib.MeasureTheory.Function.Jacobian

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator CVQKD.Resolution
namespace CVQKD.Resolution
open CVQKD.Fock

/-- Ordinary real change of variables with the exact determinant density. -/
theorem integral_weighted_ballMap (n : ℕ) (hn : 4 ≤ n)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) (f : ParameterMatrix → ℂ) :
    (∫ Z, f Z ∂weightedMeasure n) =
      ∫ Z, ‖ballMultiplier n A Z‖ ^ 2 • f (ballMap A Z) ∂weightedMeasure n := by
  rw [integral_weightedMeasure hn, integral_weightedMeasure hn]
  have h := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure ParameterMatrix) measurableSet_matrixBall
    (fun Z hZ => ((hasFDerivAt_ballMap A Z hA hZ).restrictScalars ℝ).hasFDerivWithinAt)
    (ballMap_injOn A hA) (fun Z => weightedDensity n Z • f Z)
  rw [ballMap_image A hA] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with Z hZ
  rw [smul_smul, smul_smul, mul_comm |((ballMapDeriv A Z).restrictScalars ℝ).det|,
    weightedDensity_ballMap_jacobian n hn A Z hA hZ]

theorem measurable_matrix_inverse : Measurable (fun X : ParameterMatrix => X⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

theorem measurable_ballMap (A : ParameterMatrix) : Measurable (ballMap A) := by
  unfold ballMap
  exact measurable_const.sub (((measurable_const.mul measurable_id).mul
    (measurable_matrix_inverse.comp (measurable_const.sub (measurable_const.mul measurable_id)))).mul
      measurable_const)

theorem measurable_ballMultiplier (n : ℕ) (A : ParameterMatrix) :
    Measurable (ballMultiplier n A) := by
  unfold ballMultiplier
  exact measurable_const.mul ((continuous_const.sub
    (continuous_const.matrix_mul continuous_id)).matrix_det.measurable.inv.pow_const n)

theorem differentiable_mixed_determinant (A : ParameterMatrix) :
    Differentiable ℂ (fun Z : ParameterMatrix => (1 - A.conjTranspose * Z).det) := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply]
  fun_prop

theorem differentiableOn_ballMultiplier (n : ℕ) (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    DifferentiableOn ℂ (ballMultiplier n A) matrixBall := by
  unfold ballMultiplier
  exact (((differentiable_mixed_determinant A).differentiableOn.inv
    (fun Z hZ => mixed_det_ne_zero A Z hA hZ)).pow n).const_mul _

theorem exists_bound_ballMultiplier (n : ℕ) (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖ballMultiplier n A Z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_mixed_kernel n A hA
  refine ⟨‖((Real.sqrt (normalizingDeterminant A)) ^ n : ℂ)‖ * C, fun Z hZ => ?_⟩
  simp only [ballMultiplier, norm_mul, Complex.ofReal_pow]
  exact mul_le_mul_of_nonneg_left (hC Z hZ) (norm_nonneg _)

theorem integrableOn_det_weight_of_bounded (m : ℕ) (f : ParameterMatrix → ℂ)
    (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖f Z‖ ≤ C) :
    IntegrableOn (fun Z => normalizingDeterminant Z ^ m • f Z) matrixBall volume := by
  obtain ⟨C, hC⟩ := hbound
  have : IsFiniteMeasure ((volume : Measure ParameterMatrix).restrict matrixBall) :=
    ⟨by simpa using finite_volume_matrixBall⟩
  apply (integrable_const (max C 0)).mono'
    (((continuous_normalizingDeterminant.measurable.pow_const m).smul hf).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with Z hZ
  change ‖normalizingDeterminant Z ^ m • f Z‖ ≤ max C 0
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (pow_nonneg (normalizingDeterminant_pos_of_mem hZ).le m)]
  calc
    _ ≤ 1 * max C 0 := mul_le_mul
      (pow_le_one₀ (normalizingDeterminant_pos_of_mem hZ).le (normalizingDeterminant_le_one hZ))
      ((hC Z hZ).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem integral_weighted_holomorphic (n : ℕ) (hn : 4 ≤ n)
    (f : ParameterMatrix → ℂ) (hfm : Measurable f)
    (hfd : DifferentiableOn ℂ f matrixBall)
    (hbound : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖f Z‖ ≤ C) :
    (∫ Z, f Z ∂weightedMeasure n) = f 0 := by
  have h := integral_matrixBall_weight_holomorphic (n - 4) f hfm hfd
    (integrableOn_det_weight_of_bounded (n - 4) f hfm hbound)
  rw [integral_weightedMeasure hn]
  simp only [weightedDensity, mul_smul]
  rw [integral_smul, h, smul_smul]
  have hm : Gaussian.aN n / Real.pi ^ 4 *
      (∫ Z in matrixBall, normalizingDeterminant Z ^ (n - 4)) = 1 := by
    have h := integral_weightedDensity hn
    simpa only [weightedDensity, integral_const_mul] using h
  rw [hm, one_smul]

theorem ae_matrixBall_weighted (n : ℕ) : ∀ᵐ Z ∂weightedMeasure n, Z ∈ matrixBall := by
  apply (ae_withDensity_iff (continuous_weightedDensity n).measurable.ennreal_ofReal).2
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with Z hZ
  exact fun _ => hZ

theorem ballMultiplier_norm_sq_cocycle (n : ℕ) (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    ((‖ballMultiplier n A Z‖ ^ 2 : ℝ) : ℂ) * ballMultiplier n A (ballMap A Z) =
      star (ballMultiplier n A Z) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hc := ballMultiplier_cocycle n A Z hA hZ
  calc
    _ = (star (ballMultiplier n A Z)) *
      (ballMultiplier n A (ballMap A Z) * ballMultiplier n A Z) := by
        change _ * star (ballMultiplier n A Z) * _ = _
        ring
    _ = _ := by rw [hc, mul_one]

theorem conj_ballMultiplier (n : ℕ) (A Z : ParameterMatrix) :
    star (ballMultiplier n A Z) =
      (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ) *
        (1 - Z.conjTranspose * A).det⁻¹ ^ n := by
  have hd : (1 - Z.conjTranspose * A).det = star ((1 - A.conjTranspose * Z).det) := by
    rw [← Matrix.det_conjTranspose]
    simp
  simp only [ballMultiplier, star_mul, star_pow, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, hd]
  ring

/-- Specialized determinant-kernel reproduction for bounded holomorphic scalar
functions on the actual matrix ball. All analytic ingredients are proved locally;
the measure has the exact manuscript normalization and n=4 is included. -/
theorem bounded_holomorphic_reproducing (n : ℕ) (hn : 4 ≤ n)
    (f : ParameterMatrix → ℂ) (hfm : Measurable f)
    (hfd : DifferentiableOn ℂ f matrixBall)
    (hbound : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖f Z‖ ≤ C)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (∫ Z, f Z * (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) = f A := by
  let g : ParameterMatrix → ℂ := fun Z => ballMultiplier n A Z * f (ballMap A Z)
  have hgm : Measurable g :=
    (measurable_ballMultiplier n A).mul (hfm.comp (measurable_ballMap A))
  have hgd : DifferentiableOn ℂ g matrixBall :=
    (differentiableOn_ballMultiplier n A hA).mul
      (hfd.comp (differentiableOn_ballMap A hA) (ballMap_mem_matrixBall A · hA))
  have hgb : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖g Z‖ ≤ C := by
    obtain ⟨Cj, hj⟩ := exists_bound_ballMultiplier n A hA
    obtain ⟨Cf, hf⟩ := hbound
    refine ⟨max Cj 0 * max Cf 0, fun Z hZ => ?_⟩
    rw [show g Z = ballMultiplier n A Z * f (ballMap A Z) from rfl, norm_mul]
    exact mul_le_mul ((hj Z hZ).trans (le_max_left _ _))
      ((hf _ (ballMap_mem_matrixBall A Z hA hZ)).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  have hmean := integral_weighted_holomorphic n hn g hgm hgd hgb
  have hchange := integral_weighted_ballMap n hn A hA g
  have hc : (∫ Z, g Z ∂weightedMeasure n) =
      ∫ Z, star (ballMultiplier n A Z) * f Z ∂weightedMeasure n := by
    rw [hchange]
    apply integral_congr_ae
    filter_upwards [ae_matrixBall_weighted n] with Z hZ
    dsimp [g]
    rw [ballMap_involution A Z hA hZ,
      ← mul_assoc, ballMultiplier_norm_sq_cocycle n A Z hA hZ]
    rfl
  have hc0 : g 0 = (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ) * f A := by
    simp [g, ballMultiplier]
  have hcne : (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _
      (Real.sqrt_pos.mpr (normalizingDeterminant_pos_of_mem hA)).ne')
  apply mul_left_cancel₀ hcne
  rw [← hc0, ← hmean, hc]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun Z => by dsimp only; rw [conj_ballMultiplier]; ring)

end CVQKD.Resolution
