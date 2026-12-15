import CVQKD.Operator.Definitions
import QuantumInfo.ForMathlib.HermitianMat.Inner
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem isClosed_truncatedDomain (η : ℝ) : IsClosed (truncatedDomain η) := by
  exact HermitianMat.Matrix.PosSemiDef_isClosed.preimage (continuous_const.sub
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose))

theorem measurableSet_truncatedDomain (η : ℝ) : MeasurableSet (truncatedDomain η) :=
  (isClosed_truncatedDomain η).measurableSet

theorem truncatedDomain_subset_matrixBall {η : ℝ} (hη : η < 1) :
    truncatedDomain η ⊆ matrixBall := by
  intro A hA
  have hpos : (((1 - η : ℝ) : ℂ) • (1 : ParameterMatrix)).PosDef :=
    Matrix.PosDef.one.smul (show (0 : ℂ) < ((1-η:ℝ):ℂ) by exact_mod_cast sub_pos.mpr hη)
  have hp := hpos.add_posSemidef hA
  change (1 - A * A.conjTranspose).PosDef
  convert hp using 1
  simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

theorem isCompact_truncatedDomain {η : ℝ} (hη : η < 1) :
    IsCompact (truncatedDomain η) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_truncatedDomain η)
    (isBounded_matrixBall.subset (truncatedDomain_subset_matrixBall hη))

theorem truncatedMeasure_eq_withDensity (n : ℕ) {η : ℝ} (hη : η < 1) :
    truncatedMeasure n η = ((volume : Measure ParameterMatrix).restrict (truncatedDomain η)).withDensity
      (fun A => ENNReal.ofReal (CVQKD.Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant A)⁻¹ ^ 4)) := by
  rw [truncatedMeasure, manuscriptMeasure, restrict_withDensity (measurableSet_truncatedDomain η),
    Measure.restrict_restrict (measurableSet_truncatedDomain η),
    Set.inter_eq_left.mpr (truncatedDomain_subset_matrixBall hη)]

theorem isFiniteMeasure_truncatedMeasure (n : ℕ) {η : ℝ} (hη : η < 1) :
    IsFiniteMeasure (truncatedMeasure n η) := by
  rw [truncatedMeasure_eq_withDensity n hη]
  apply isFiniteMeasure_withDensity
  have hcont : ContinuousOn (fun A : ParameterMatrix =>
      CVQKD.Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant A)⁻¹ ^ 4) (truncatedDomain η) := by
    apply continuousOn_const.mul
    exact (continuous_normalizingDeterminant.continuousOn.inv₀
      (fun A hA => (normalizingDeterminant_pos_of_mem
        (truncatedDomain_subset_matrixBall hη hA)).ne')).pow 4
  have hi := hcont.integrableOn_compact (μ := (volume : Measure ParameterMatrix)) (isCompact_truncatedDomain hη)
  have hf := (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral
  simp only [Real.norm_eq_abs] at hf
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono (fun A => ENNReal.ofReal_le_ofReal
    (le_abs_self _))) hf)

theorem ae_mem_truncatedDomain (n : ℕ) (η : ℝ) :
    ∀ᵐ A ∂truncatedMeasure n η, A ∈ truncatedDomain η :=
  ae_restrict_mem (measurableSet_truncatedDomain η)

theorem ae_mem_matrixBall_truncatedMeasure (n : ℕ) {η : ℝ} (hη : η < 1) :
    ∀ᵐ A ∂truncatedMeasure n η, A ∈ matrixBall :=
  (ae_mem_truncatedDomain n η).mono (fun _ hA => truncatedDomain_subset_matrixBall hη hA)

end CVQKD.Operator
