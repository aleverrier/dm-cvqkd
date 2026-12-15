import CVQKD.Heterodyne.Bra
import CVQKD.Heterodyne.Resolution
import CVQKD.Heterodyne.RecordedMeasure

/-! Weak heterodyne normalization with an arbitrary separable retained Hilbert
space. Tonelli is applied only to scalar nonnegative coordinate energies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Topology Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification

variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Continuous dependence of the actual retained optical bra on the amplitude. -/
theorem continuous_opticalBra :
    Continuous (fun α : Amplitudes M => eveBra (E := E) (opticalCoherent α)) :=
  continuous_eveBra.comp continuous_opticalCoherent

theorem continuous_opticalBra_apply (ψ : EveSpace (Occupation M) E) :
    Continuous (fun α : Amplitudes M => eveBra (opticalCoherent α) ψ) :=
  continuous_opticalBra.clm_apply continuous_const

variable [SeparableSpace E]

/-- Exact retained-register POVM normalization, in nonnegative Tonelli form. -/
theorem lintegral_opticalBra_norm_sq (ψ : EveSpace (Occupation M) E) :
    (∫⁻ α, ENNReal.ofReal (‖eveBra (opticalCoherent α) ψ‖ ^ 2) ∂opticalMeasure M) =
      ENNReal.ofReal (‖ψ‖ ^ 2) := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  let : Countable κ := hilbertBasis_countable b
  calc
    _ = ∫⁻ α, ∑' k, ENNReal.ofReal
        (‖opticalAmplitude (eveCoordinate (b k) ψ) α‖ ^ 2) ∂opticalMeasure M := by
      apply lintegral_congr
      intro α
      rw [hilbertBasis_norm_sq_ofReal b]
      simp only [inner_eveBra, opticalAmplitude]
    _ = ∑' k, ∫⁻ α, ENNReal.ofReal
        (‖opticalAmplitude (eveCoordinate (b k) ψ) α‖ ^ 2) ∂opticalMeasure M := by
      apply lintegral_tsum
      intro k
      exact (ENNReal.continuous_ofReal.comp
        ((continuous_opticalAmplitude (eveCoordinate (b k) ψ)).norm.pow 2)).measurable.aemeasurable
    _ = ∑' k, ENNReal.ofReal (‖eveCoordinate (b k) ψ‖ ^ 2) := by
      simp only [lintegral_opticalAmplitude_norm_sq]
    _ = _ := eveCoordinate_tsum_norm_sq b ψ

/-- The actual retained optical field has integrable squared Hilbert norm. -/
theorem integrable_opticalBra_norm_sq (ψ : EveSpace (Occupation M) E) :
    Integrable (fun α => ‖eveBra (opticalCoherent α) ψ‖ ^ 2) (opticalMeasure M) := by
  refine ⟨((continuous_opticalBra_apply ψ).norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_pow, abs_norm, lintegral_opticalBra_norm_sq]
  exact ENNReal.ofReal_lt_top

/-- Normalization of the actual ideal heterodyne POVM with unrestricted separable Eve. -/
theorem integral_opticalBra_norm_sq (ψ : EveSpace (Occupation M) E) :
    (∫ α, ‖eveBra (opticalCoherent α) ψ‖ ^ 2 ∂opticalMeasure M) = ‖ψ‖ ^ 2 := by
  have h := lintegral_opticalBra_norm_sq ψ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_opticalBra_norm_sq ψ)
    (Eventually.of_forall (fun _ => sq_nonneg _))] at h
  have hh := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (sq_nonneg _)] using hh

/-- The same retained-register identity in ordinary unscaled real/imaginary volume. -/
theorem integral_opticalBra_norm_sq_volume (ψ : EveSpace (Occupation M) E) :
    (∫ α : Amplitudes M, ‖eveBra (opticalCoherent α) ψ‖ ^ 2) =
      Real.pi ^ Fintype.card M * ‖ψ‖ ^ 2 := by
  have h := integral_opticalBra_norm_sq ψ
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h
  calc
    _ = Real.pi ^ Fintype.card M *
        ((Real.pi ^ Fintype.card M)⁻¹ * ∫ α, ‖eveBra (opticalCoherent α) ψ‖ ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), one_mul]
    _ = _ := by rw [h]

theorem integrable_opticalBra_norm_sq_volume (ψ : EveSpace (Occupation M) E) :
    Integrable (fun α : Amplitudes M => ‖eveBra (opticalCoherent α) ψ‖ ^ 2) volume :=
  (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp
    (integrable_opticalBra_norm_sq ψ)

/-- The literal honest-record packing is continuous, including Bob's conjugation. -/
theorem continuous_recordAmplitude (n : ℕ) :
    Continuous (fun z : VirtualSymmetry.Outcome n × VirtualSymmetry.Outcome n =>
      recordAmplitude n z.1 z.2) :=
  (recordAmplitudeIsometry n).continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

/-- Ordinary-volume integrability of the actual retained-Eve field in both honest records. -/
theorem integrable_recorded_opticalBra_norm_sq (n : ℕ)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    Integrable (fun z : VirtualSymmetry.Outcome n × VirtualSymmetry.Outcome n =>
      ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) ψ‖ ^ 2) (volume.prod volume) :=
  (recordAmplitude_measurePreserving n).integrable_comp_of_integrable
    (integrable_opticalBra_norm_sq_volume ψ)

/-- Exact recorded full-Eve Parseval identity, with factor π^(2n) in ordinary volume. -/
theorem integral_recorded_opticalBra_norm_sq (n : ℕ)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    (∫ z : VirtualSymmetry.Outcome n × VirtualSymmetry.Outcome n,
      ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) ψ‖ ^ 2 ∂volume.prod volume) =
        Real.pi ^ (2 * n) * ‖ψ‖ ^ 2 := by
  rw [(recordAmplitude_measurePreserving n).integral_comp
    (recordAmplitudeMeasurableEquiv n).measurableEmbedding
    (fun α => ‖eveBra (opticalCoherent α) ψ‖ ^ 2), integral_opticalBra_norm_sq_volume]
  simp only [ABModes, Fintype.card_prod, Fintype.card_fin, mul_comm n 2]

/-- Tonelli-ready recorded normalization for arbitrary separable retained Eve. -/
theorem lintegral_recorded_opticalBra_norm_sq (n : ℕ)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    (∫⁻ z : VirtualSymmetry.Outcome n × VirtualSymmetry.Outcome n,
      ENNReal.ofReal (‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) ψ‖ ^ 2)
        ∂volume.prod volume) = ENNReal.ofReal (Real.pi ^ (2 * n) * ‖ψ‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_recorded_opticalBra_norm_sq n ψ)
    (Eventually.of_forall (fun _ => sq_nonneg _)), integral_recorded_opticalBra_norm_sq]

end CVQKD.Heterodyne
