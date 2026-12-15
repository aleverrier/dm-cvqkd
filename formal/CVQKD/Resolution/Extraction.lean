import CVQKD.Resolution.KernelFourier
import CVQKD.Resolution.KernelBound
import CVQKD.Resolution.WeightedMeasure
import CVQKD.Resolution.AmplitudeAnalysis

/- Finite Fourier extraction from an explicitly displayed functional identity.
FiniteResolution supplies that identity using the proved bounded holomorphic
reproducing theorem. These intermediate implications introduce no axioms. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric Real
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem ae_mem_matrixBall_weighted (n : ℕ) :
    ∀ᵐ Z ∂weightedMeasure n, Z ∈ matrixBall := by
  apply (ae_withDensity_iff (continuous_weightedDensity n).measurable.ennreal_ofReal).2
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with Z hZ
  exact fun _ => hZ

theorem extract_sector_integral_of_reproducing (n : ℕ) (hn : 4 ≤ n) (k l : ℕ)
    (f : ParameterMatrix → ℂ) (hfm : Measurable f)
    (hfi : Integrable f (weightedMeasure n))
    (hphase : ∀ z : ℂ, ∀ A : ParameterMatrix, f (z • A) = z ^ k * f A)
    (hrep : ∀ A ∈ matrixBall,
      (∫ Z, f Z * (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) = f A)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (∫ Z, f Z * inner ℂ (coherentSector n l Z) (coherentSector n l A) ∂weightedMeasure n) =
      if k = l then f A else 0 := by
  let ν := weightedMeasure n
  have : IsFiniteMeasure ν := weightedMeasure_finite hn
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let F : ℝ → ParameterMatrix → ℂ := fun θ Z =>
    conj (circleMap 0 1 θ) ^ l * (f Z * (1 - Z.conjTranspose * (circleMap 0 1 θ • A)).det⁻¹ ^ n)
  have hz (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  obtain ⟨C, hC⟩ := exists_bound_mixed_kernel_phase n A hA
  have hF : Measurable (Function.uncurry F) := by
    dsimp [F]
    fun_prop
  have hmem : ∀ᵐ p : ℝ × ParameterMatrix ∂μ.prod ν, p.2 ∈ matrixBall :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_matrixBall)).2
      (Filter.Eventually.of_forall (fun _ => ae_mem_matrixBall_weighted n))
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply ((hfi.norm.const_mul C).comp_snd μ).mono' hF.aestronglyMeasurable
    filter_upwards [hmem] with p hp
    dsimp [Function.uncurry, F]
    simp only [norm_mul, norm_pow, Complex.norm_conj, norm_circleMap_zero, abs_one,
      one_pow, one_mul]
    simpa only [mul_comm C, norm_pow] using mul_le_mul_of_nonneg_left
      (hC p.2 hp _ (hz p.1)) (norm_nonneg (f p.2))
  have hswap := integral_integral_swap hi
  have hin (θ : ℝ) : (∫ Z, F θ Z ∂ν) =
      conj (circleMap 0 1 θ) ^ l * (circleMap 0 1 θ) ^ k * f A := by
    rw [show (∫ Z, F θ Z ∂ν) = conj (circleMap 0 1 θ) ^ l *
      (∫ Z, f Z * (1 - Z.conjTranspose * (circleMap 0 1 θ • A)).det⁻¹ ^ n ∂ν) by
        exact integral_const_mul _ _]
    rw [hrep _ ((matrixBall_phase_iff _ (hz θ) A).2 hA), hphase]
    ring
  have hfirst : (2 * Real.pi)⁻¹ • (∫ θ, ∫ Z, F θ Z ∂ν ∂μ) =
      if k = l then f A else 0 := by
    simp_rw [hin]
    have h := circleAverage_conj_pow_mul_pow l k
    have he : circleAverage (fun z : ℂ => conj z ^ l * z ^ k * f A) 0 1 =
        (circleAverage (fun z : ℂ => conj z ^ l * z ^ k) 0 1) * f A := by
      simp only [circleAverage_def, intervalIntegral.integral_mul_const, smul_mul_assoc]
    rw [h] at he
    simpa only [circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      μ, ite_mul, one_mul, zero_mul, eq_comm] using he
  have hsecond : (2 * Real.pi)⁻¹ • (∫ Z, ∫ θ, F θ Z ∂μ ∂ν) =
      ∫ Z, f Z * inner ℂ (coherentSector n l Z) (coherentSector n l A) ∂ν := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [ae_mem_matrixBall_weighted n] with Z hZ
    have he : (2 * Real.pi)⁻¹ • (∫ θ, F θ Z ∂μ) = f Z *
      circleAverage (fun z : ℂ => conj z ^ l * (1 - Z.conjTranspose * (z • A)).det⁻¹ ^ n) 0 1 := by
      rw [circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      dsimp only [μ, F]
      rw [mul_smul_comm, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun θ => by ring)
    rw [he, circleAverage_determinant_kernel_coefficient n (by omega) Z A hZ hA l]
  exact hsecond.symm.trans ((congrArg (fun x : ℂ => (2 * Real.pi)⁻¹ • x) hswap).symm.trans hfirst)

theorem sectorIntegral_of_reproducing (n : ℕ) (hn : 4 ≤ n)
    (hrep : ∀ (k : ℕ) (u : PhysicalSpace n), u ∈ pairSector n k →
      ∀ A ∈ matrixBall,
        (∫ Z, inner ℂ u (coherentSector n k Z) *
          (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) =
            inner ℂ u (coherentSector n k A))
    (k l : ℕ) (u v : PhysicalSpace n) (hu : u ∈ pairSector n k) (hv : v ∈ pairSector n l) :
    (∫ Z, sectorMatrixElement n k l u v Z ∂manuscriptMeasure n) =
      if k = l then inner ℂ u v else 0 := by
  classical
  rw [integral_sectorMatrixElement_eq_weightedMeasure hn]
  have hv' : v ∈ Submodule.span ℂ
      {w : PhysicalSpace n | ∃ A ∈ matrixBall, w = coherentSector n l A} := by
    rw [span_coherentSector_matrixBall_eq_pairSector]
    exact hv
  refine Submodule.span_induction (p := fun v _ =>
    (∫ Z, rawSectorMatrixElement n k l u v Z ∂weightedMeasure n) =
      if k = l then inner ℂ u v else 0) ?_ ?_ ?_ ?_ hv'
  · rintro v ⟨A, hA, rfl⟩
    have he := extract_sector_integral_of_reproducing n hn k l
      (fun Z => inner ℂ u (coherentSector n k Z))
      (measurable_sectorAmplitude n k u) (integrable_sectorAmplitude_weightedMeasure hn k u)
      (fun z A => by rw [coherentSector_phase, inner_smul_right])
      (hrep k u hu) A hA
    by_cases hkl : k = l
    · subst l
      simpa only [rawSectorMatrixElement, if_pos rfl] using he
    · simpa only [rawSectorMatrixElement, if_neg hkl] using he
  · simp [rawSectorMatrixElement]
  · intro v w _ _ ihv ihw
    simp only [rawSectorMatrixElement, inner_add_right, mul_add]
    change (∫ Z, rawSectorMatrixElement n k l u v Z +
      rawSectorMatrixElement n k l u w Z ∂weightedMeasure n) = _
    rw [integral_add (integrable_rawSectorMatrixElement_weightedMeasure hn k l u v)
      (integrable_rawSectorMatrixElement_weightedMeasure hn k l u w)]
    rw [ihv, ihw]
    split_ifs <;> simp
  · intro a v _ ihv
    have he : (fun Z => rawSectorMatrixElement n k l u (a • v) Z) =
        fun Z => a * rawSectorMatrixElement n k l u v Z := by
      funext Z
      simp only [rawSectorMatrixElement, inner_smul_right]
      ring
    rw [he, integral_const_mul, ihv]
    split_ifs <;> simp [inner_smul_right]

#print axioms extract_sector_integral_of_reproducing
#print axioms sectorIntegral_of_reproducing
end CVQKD.Resolution
