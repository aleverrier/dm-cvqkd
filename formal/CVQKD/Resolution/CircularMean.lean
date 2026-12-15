import CVQKD.Resolution.Measure
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
namespace CVQKD.Resolution
open CVQKD.Fock

private def complexPhaseIsometry (z : ℂ) (hz : ‖z‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ z
    (by intro h; simp [h] at hz)).restrictScalars ℝ
  norm_map' x := by simp [hz]

theorem parameterMatrix_phase_measurePreserving (z : ℂ) (hz : ‖z‖ = 1) :
    MeasurePreserving (fun A : ParameterMatrix => z • A) := by
  exact volume_preserving_pi (fun _ : Fin 2 => volume_preserving_pi
    (fun _ : Fin 2 => (complexPhaseIsometry z hz).measurePreserving))

def parameterMatrixPhaseEquiv (z : ℂ) (hz : ‖z‖ = 1) : ParameterMatrix ≃L[ℂ] ParameterMatrix :=
  (LinearEquiv.smulOfNeZero ℂ ParameterMatrix z
    (by intro h; simp [h] at hz)).toContinuousLinearEquiv

private theorem phase_mul_conjTranspose (z : ℂ) (A : ParameterMatrix) :
    (z • A) * (z • A).conjTranspose = ‖z‖ ^ 2 • (A * A.conjTranspose) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z

theorem normalizingDeterminant_phase (z : ℂ) (hz : ‖z‖ = 1) (A : ParameterMatrix) :
    normalizingDeterminant (z • A) = normalizingDeterminant A := by
  simp only [normalizingDeterminant_eq_re_det, phase_mul_conjTranspose, hz, one_pow, one_smul]

theorem matrixBall_phase_iff (z : ℂ) (hz : ‖z‖ = 1) (A : ParameterMatrix) :
    z • A ∈ matrixBall ↔ A ∈ matrixBall := by
  simp only [matrixBall, mem_ofPred_eq, phase_mul_conjTranspose, hz, one_pow, one_smul]

theorem integral_matrixBall_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℂ) (hz : ‖z‖ = 1) (f : ParameterMatrix → E) :
    (∫ A in matrixBall, f (z • A)) = ∫ A in matrixBall, f A := by
  have h := (parameterMatrix_phase_measurePreserving z hz).setIntegral_preimage_emb
    (parameterMatrixPhaseEquiv z hz).toHomeomorph.measurableEmbedding f matrixBall
  have he : (fun A : ParameterMatrix => z • A) ⁻¹' matrixBall = matrixBall := by
    ext A
    exact matrixBall_phase_iff z hz A
  simpa only [he] using h

theorem matrixBall_smul_mem (A : ParameterMatrix) (hA : A ∈ matrixBall)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : z • A ∈ matrixBall := by
  by_cases hz0 : z = 0
  · subst z
    simpa [matrixBall] using (Matrix.PosDef.one : (1 : ParameterMatrix).PosDef)
  have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hnonneg : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdef := (hA.smul hpos).add_posSemidef (Matrix.PosSemidef.one.smul hnonneg)
  change (1 - (z • A) * (z • A).conjTranspose).PosDef
  rw [phase_mul_conjTranspose]
  convert hdef using 1
  simp only [smul_sub, sub_smul, one_smul]
  module

theorem circleAverage_matrixBall (f : ParameterMatrix → ℂ)
    (hf : DifferentiableOn ℂ f matrixBall) (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    Real.circleAverage (fun z : ℂ => f (z • A)) 0 1 = f 0 := by
  have hclosed : MapsTo (fun z : ℂ => z • A) (closedBall 0 1) matrixBall := by
    intro z hz
    exact matrixBall_smul_mem A hA z (by simpa only [mem_closedBall, dist_zero_right] using hz)
  have hd : DifferentiableOn ℂ (fun z : ℂ => f (z • A)) (closedBall 0 1) :=
    hf.comp (differentiable_id.smul_const A).differentiableOn hclosed
  have hmean := DiffContOnCl.circleAverage (R := 1) (c := (0 : ℂ))
    (by simpa only [abs_one] using hd.diffContOnCl_ball (c := (0 : ℂ)) (R := 1) (Subset.refl _))
  simpa using hmean

theorem integrableOn_matrixBall_weight_phase (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (f : ParameterMatrix → ℂ)
    (hf : IntegrableOn (fun A => normalizingDeterminant A ^ m • f A) matrixBall) :
    IntegrableOn (fun A => normalizingDeterminant A ^ m • f (z • A)) matrixBall := by
  have h := ((parameterMatrix_phase_measurePreserving z hz).integrableOn_comp_preimage
    (parameterMatrixPhaseEquiv z hz).toHomeomorph.measurableEmbedding).2 hf
  have he : (fun A : ParameterMatrix => z • A) ⁻¹' matrixBall = matrixBall := by
    ext A
    exact matrixBall_phase_iff z hz A
  rw [he] at h
  change IntegrableOn (fun A => normalizingDeterminant (z • A) ^ m • f (z • A)) matrixBall at h
  simpa only [normalizingDeterminant_phase z hz] using h

theorem integral_matrixBall_weight_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (f : ParameterMatrix → E) :
    (∫ A in matrixBall, normalizingDeterminant A ^ m • f (z • A)) =
      ∫ A in matrixBall, normalizingDeterminant A ^ m • f A := by
  simpa only [normalizingDeterminant_phase z hz] using
    integral_matrixBall_phase z hz (fun A => normalizingDeterminant A ^ m • f A)

/-- Mean value with the actual ordinary-volume determinant weight. The only
integrability hypothesis is the one on the displayed integrand; no mean-value
identity or measure-preservation premise is assumed. -/
theorem integral_matrixBall_weight_holomorphic (m : ℕ) (f : ParameterMatrix → ℂ)
    (hfm : Measurable f) (hfd : DifferentiableOn ℂ f matrixBall)
    (hfi : IntegrableOn (fun A => normalizingDeterminant A ^ m • f A) matrixBall) :
    (∫ A in matrixBall, normalizingDeterminant A ^ m • f A) =
      (∫ A in matrixBall, normalizingDeterminant A ^ m) • f 0 := by
  let ν : Measure ParameterMatrix := volume.restrict matrixBall
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let F : ℝ → ParameterMatrix → ℂ := fun θ A =>
    normalizingDeterminant A ^ m • f (circleMap 0 1 θ • A)
  have hz (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hrot : Continuous (fun p : ℝ × ParameterMatrix => circleMap 0 1 p.1 • p.2) := by
    fun_prop
  have hF : Measurable (Function.uncurry F) :=
    ((continuous_normalizingDeterminant.measurable.comp measurable_snd).pow_const m).smul
      (hfm.comp hrot.measurable)
  have hs (θ : ℝ) : Integrable (F θ) ν :=
    integrableOn_matrixBall_weight_phase m _ (hz θ) f hfi
  have hnorm (θ : ℝ) : (∫ A, ‖F θ A‖ ∂ν) =
      ∫ A in matrixBall, ‖normalizingDeterminant A ^ m • f A‖ := by
    simpa only [F, ν, normalizingDeterminant_phase _ (hz θ)] using
      integral_matrixBall_phase _ (hz θ) (fun A => ‖normalizingDeterminant A ^ m • f A‖)
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall hs, ?_⟩
    change Integrable (fun θ => ∫ A, ‖F θ A‖ ∂ν) μ
    simp_rw [hnorm]
    exact integrable_const _
  have hswap := integral_integral_swap hi
  have hint (θ : ℝ) : (∫ A, F θ A ∂ν) =
      ∫ A in matrixBall, normalizingDeterminant A ^ m • f A :=
    integral_matrixBall_weight_phase m _ (hz θ) f
  have hmean (A : ParameterMatrix) (hA : A ∈ matrixBall) :
      (2 * Real.pi)⁻¹ • (∫ θ, F θ A ∂μ) = normalizingDeterminant A ^ m • f 0 := by
    rw [show (∫ θ, F θ A ∂μ) = normalizingDeterminant A ^ m •
      ∫ θ in Ioc 0 (2 * Real.pi), f (circleMap 0 1 θ • A) by
        exact integral_smul _ _]
    rw [smul_comm]
    have hc := circleAverage_matrixBall f hfd A hA
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity)] at hc
    rw [hc]
  calc
    _ = (2 * Real.pi)⁻¹ • (∫ θ, ∫ A, F θ A ∂ν ∂μ) := by
      simp_rw [hint]
      simp only [integral_const, μ, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
      rw [inv_smul_smul₀ (by positivity : 2 * Real.pi ≠ 0)]
    _ = (2 * Real.pi)⁻¹ • (∫ A, ∫ θ, F θ A ∂μ ∂ν) := congrArg _ hswap
    _ = ∫ A, (2 * Real.pi)⁻¹ • (∫ θ, F θ A ∂μ) ∂ν := (integral_smul _ _).symm
    _ = ∫ A in matrixBall, normalizingDeterminant A ^ m • f 0 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
      exact hmean A hA
    _ = _ := integral_smul_const _ _

end CVQKD.Resolution
