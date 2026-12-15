import CVQKD.Operator.Definitions
import CVQKD.Resolution.CircularMean
import CVQKD.Resolution.KernelFourier

noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem truncatedDomain_phase_iff (η : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (A : ParameterMatrix) : z • A ∈ truncatedDomain η ↔ A ∈ truncatedDomain η := by
  simp only [truncatedDomain, mem_ofPred_eq, phase_self_mul_conjTranspose A z hz]

theorem manuscriptMeasure_phase_measurePreserving (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    MeasurePreserving (fun A : ParameterMatrix => z • A)
      (manuscriptMeasure n) (manuscriptMeasure n) := by
  let e := parameterMatrixPhaseEquiv z hz
  have he : MeasurableEmbedding (fun A : ParameterMatrix => z • A) :=
    e.toHomeomorph.measurableEmbedding
  have hb : MeasurePreserving (fun A : ParameterMatrix => z • A)
      (volume.restrict matrixBall) (volume.restrict matrixBall) := by
    have h := (parameterMatrix_phase_measurePreserving z hz).restrict_preimage_emb he matrixBall
    have hp : (fun A : ParameterMatrix => z • A) ⁻¹' matrixBall = matrixBall := by
      ext A
      exact matrixBall_phase_iff z hz A
    simpa only [hp] using h
  refine ⟨he.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply he.measurable hs]
  change ((volume.restrict matrixBall).withDensity
      (fun A => ENNReal.ofReal (manuscriptDensity n A)))
        ((fun A : ParameterMatrix => z • A) ⁻¹' s) =
    ((volume.restrict matrixBall).withDensity
      (fun A => ENNReal.ofReal (manuscriptDensity n A))) s
  rw [withDensity_apply _ (hs.preimage he.measurable), withDensity_apply _ hs]
  have h := (hb.restrict_preimage_emb he s).lintegral_comp_emb he
    (fun A => ENNReal.ofReal (manuscriptDensity n A))
  simpa only [manuscriptDensity, CVQKD.Resolution.normalizingDeterminant_phase z hz] using h

theorem truncatedMeasure_phase_measurePreserving (n : ℕ) (η : ℝ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    MeasurePreserving (fun A : ParameterMatrix => z • A)
      (truncatedMeasure n η) (truncatedMeasure n η) := by
  have h := (manuscriptMeasure_phase_measurePreserving n z hz).restrict_preimage_emb
    (parameterMatrixPhaseEquiv z hz).toHomeomorph.measurableEmbedding (truncatedDomain η)
  have hp : (fun A : ParameterMatrix => z • A) ⁻¹' truncatedDomain η = truncatedDomain η := by
    ext A
    exact truncatedDomain_phase_iff η z hz A
  simpa only [hp, truncatedMeasure] using h

theorem integral_truncatedMeasure_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (η : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (f : ParameterMatrix → E) :
    (∫ A, f (z • A) ∂truncatedMeasure n η) = ∫ A, f A ∂truncatedMeasure n η :=
  (truncatedMeasure_phase_measurePreserving n η z hz).integral_comp
    (parameterMatrixPhaseEquiv z hz).toHomeomorph.measurableEmbedding f

theorem normalizedSector_phase (n k : ℕ) (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    normalizedSector n k (z • A) = z ^ k • normalizedSector n k A := by
  simp only [normalizedSector, CVQKD.Resolution.normalizingDeterminant_phase z hz,
    coherentSector_phase, smul_comm (Real.sqrt (normalizingDeterminant A) ^ n)]

theorem sectorMatrixElement_phase (n k l : ℕ) (u v : PhysicalSpace n)
    (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    sectorMatrixElement n k l u v (z • A) =
      (conj z ^ l * z ^ k) * sectorMatrixElement n k l u v A := by
  simp only [sectorMatrixElement, normalizedSector_phase n k A z hz,
    normalizedSector_phase n l A z hz, inner_smul_left, inner_smul_right, map_pow]
  ring

/-- Cancellation is for the restricted parameter measure, and the test vectors
may be arbitrary ambient Hilbert-space vectors. -/
theorem integral_truncated_sectorMatrixElement_eq_zero (n k l : ℕ) (η : ℝ)
    (hkl : k ≠ l) (u v : PhysicalSpace n) :
    (∫ A, sectorMatrixElement n k l u v A ∂truncatedMeasure n η) = 0 := by
  let I : ℂ := ∫ A, sectorMatrixElement n k l u v A ∂truncatedMeasure n η
  have hi (z : ℂ) (hz : ‖z‖ = 1) : (conj z ^ l * z ^ k) * I = I := by
    have h := integral_truncatedMeasure_phase n η z hz (sectorMatrixElement n k l u v)
    simp_rw [sectorMatrixElement_phase n k l u v _ z hz] at h
    simpa only [integral_const_mul, I] using h
  have hav : Real.circleAverage (fun z : ℂ => conj z ^ l * z ^ k * I) 0 1 = I := by
    calc
      _ = Real.circleAverage (fun _ : ℂ => I) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        exact hi z (by simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hz)
      _ = I := Real.circleAverage_const I 0 1
  have hmul : Real.circleAverage (fun z : ℂ => conj z ^ l * z ^ k * I) 0 1 =
      Real.circleAverage (fun z : ℂ => conj z ^ l * z ^ k) 0 1 * I := by
    simp only [Real.circleAverage_def, intervalIntegral.integral_mul_const, smul_mul_assoc]
  rw [circleAverage_conj_pow_mul_pow, if_neg (Ne.symm hkl), zero_mul] at hmul
  exact hav.symm.trans hmul

end CVQKD.Operator
