import CVQKD.Energy.Definitions

/-! Generic finite-mode optical output fields, with arbitrary separable Eve.
The actual optical bra and its full retained resolution are reused. Weighted
fields use ordinary volume and the fixed coefficient from Energy.Definitions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The literal optical sandwich, integrated against `opticalMeasure`. -/
def opticalDensity (ρ : HermitianTC (EveSpace (Occupation M) E))
    (α : Amplitudes M) : HermitianTC E :=
  sandwichMap (eveBra (opticalCoherent α)) ρ

theorem opticalDensity_positive {ρ : HermitianTC (EveSpace (Occupation M) E)}
    (hρ : Positive ρ) (α : Amplitudes M) : Positive (opticalDensity ρ α) :=
  sandwichMap_positive _ hρ

theorem continuous_opticalDensity (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Continuous (opticalDensity ρ) :=
  (continuous_sandwichMap ρ).comp continuous_opticalBra

theorem opticalDensity_sub (ρ σ : HermitianTC (EveSpace (Occupation M) E))
    (α : Amplitudes M) : opticalDensity (ρ - σ) α = opticalDensity ρ α - opticalDensity σ α :=
  (sandwichMap _).map_sub ρ σ

/-- Exact positive-column trace identity for the actual unweighted field. -/
theorem opticalDensity_hasSum_trace {ι : Type*}
    (b : HilbertBasis ι ℂ (EveSpace (Occupation M) E))
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) (α : Amplitudes M) :
    HasSum (fun i => ‖eveBra (opticalCoherent α) (CFC.sqrt (operator ρ) (b i))‖ ^ 2)
      (realTrace (opticalDensity ρ α)) :=
  positive_hasSum_sandwich_trace b hρ _

variable [SeparableSpace E]

/-- Full normalization without a purity, rank or photon expectation premise. -/
theorem lintegral_opticalDensity_trace
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    (∫⁻ α, ENNReal.ofReal (realTrace (opticalDensity ρ α)) ∂opticalMeasure M) =
      ENNReal.ofReal (realTrace ρ) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := EveSpace (Occupation M) E)
  let : Countable ι := CVQKD.TraceClass.hilbertBasis_countable b
  let v := fun i => CFC.sqrt (operator ρ) (b i)
  have hp (α : Amplitudes M) :
      ENNReal.ofReal (realTrace (opticalDensity ρ α)) =
        ∑' i, ENNReal.ofReal (‖eveBra (opticalCoherent α) (v i)‖ ^ 2) := by
    rw [← (opticalDensity_hasSum_trace b hρ α).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        (opticalDensity_hasSum_trace b hρ α).summable]
  simp_rw [hp]
  have hm (i : ι) : AEMeasurable (fun α : Amplitudes M =>
      ENNReal.ofReal (‖eveBra (opticalCoherent α) (v i)‖ ^ 2)) (opticalMeasure M) :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_opticalBra_apply (v i)).norm.pow 2)).measurable.aemeasurable
  rw [lintegral_tsum hm]
  simp_rw [lintegral_opticalBra_norm_sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    (positive_hasSum_sqrt_columns b hρ).summable,
    (positive_hasSum_sqrt_columns b hρ).tsum_eq]

theorem integrable_opticalDensity_trace
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    Integrable (fun α => realTrace (opticalDensity ρ α)) (opticalMeasure M) := by
  refine ⟨((traceCLM (H := E)).continuous.comp (continuous_opticalDensity ρ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg ((opticalDensity_positive hρ _).trace_nonneg)]
  rw [lintegral_opticalDensity_trace hρ]
  exact ENNReal.ofReal_lt_top

theorem integral_opticalDensity_trace
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    (∫ α, realTrace (opticalDensity ρ α) ∂opticalMeasure M) = realTrace ρ := by
  have h := lintegral_opticalDensity_trace hρ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_opticalDensity_trace hρ)
    (Eventually.of_forall (fun α => (opticalDensity_positive hρ α).trace_nonneg))] at h
  have hh := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg
    (fun α => (opticalDensity_positive hρ α).trace_nonneg)),
    ENNReal.toReal_ofReal hρ.trace_nonneg] using hh

theorem integrable_opticalDensity_of_positive
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    Integrable (opticalDensity ρ) (opticalMeasure M) := by
  apply (integrable_opticalDensity_trace hρ).mono'
    (continuous_opticalDensity ρ).aestronglyMeasurable
  exact Eventually.of_forall (fun α => (opticalDensity_positive hρ α).traceNorm_eq.le)

theorem integrable_opticalDensity (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Integrable (opticalDensity ρ) (opticalMeasure M) := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := positive_decomposition ρ
  exact ((integrable_opticalDensity_of_positive hP).sub
    (integrable_opticalDensity_of_positive hQ)).congr
      (Eventually.of_forall (fun α => (opticalDensity_sub P Q α).symm))

theorem integrable_opticalDensity_volume (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Integrable (opticalDensity ρ) volume :=
  (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp
    (integrable_opticalDensity ρ)

omit [SeparableSpace E] in
def weightedDensityMap (a : Amplitudes M → ℝ) (α : Amplitudes M) :
    HermitianTC (EveSpace (Occupation M) E) →ₗ[ℝ] HermitianTC E :=
  (a α * (Real.pi ^ Fintype.card M)⁻¹) • sandwichMap (eveBra (opticalCoherent α))

omit [SeparableSpace E] in
@[simp] theorem weightedDensityMap_apply (a : Amplitudes M → ℝ) (α : Amplitudes M)
    (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    weightedDensityMap a α ρ = weightedDensity M a ρ α := rfl

omit [SeparableSpace E] in
theorem weightedDensity_positive {a : Amplitudes M → ℝ} (ha : ∀ α, 0 ≤ a α)
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) (α : Amplitudes M) :
    Positive (weightedDensity M a ρ α) :=
  (sandwichMap_positive _ hρ).smul (mul_nonneg (ha α) (by positivity))

omit [SeparableSpace E] in
theorem weightedDensity_sub (a : Amplitudes M → ℝ)
    (ρ σ : HermitianTC (EveSpace (Occupation M) E)) (α : Amplitudes M) :
    weightedDensity M a (ρ - σ) α = weightedDensity M a ρ α - weightedDensity M a σ α :=
  (weightedDensityMap a α).map_sub ρ σ

omit [SeparableSpace E] in
theorem stronglyMeasurable_weightedDensity {a : Amplitudes M → ℝ} (ha : Measurable a)
    (ρ : HermitianTC (EveSpace (Occupation M) E)) : StronglyMeasurable (weightedDensity M a ρ) :=
  (ha.stronglyMeasurable.mul_const _).smul (continuous_opticalDensity ρ).stronglyMeasurable

theorem integrable_weightedDensity {a : Amplitudes M → ℝ} (ha : Measurable a)
    (hb : ∀ α, 0 ≤ a α ∧ a α ≤ 1) (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Integrable (weightedDensity M a ρ) volume := by
  apply ((integrable_opticalDensity_volume ρ).norm.const_mul
    ((Real.pi ^ Fintype.card M)⁻¹)).mono' (stronglyMeasurable_weightedDensity ha ρ).aestronglyMeasurable
  filter_upwards with α
  change ‖(a α * (Real.pi ^ Fintype.card M)⁻¹) • opticalDensity ρ α‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hb α).1 (by positivity))]
  exact mul_le_mul_of_nonneg_right
    (by simpa using (mul_le_mul_of_nonneg_right (hb α).2
      (show 0 ≤ (Real.pi ^ Fintype.card M)⁻¹ from by positivity))) (norm_nonneg _)

/-- Accepted mass is bounded by the original trace, with no normalization. -/
theorem integral_weightedDensity_trace_le {a : Amplitudes M → ℝ} (ha : Measurable a)
    (hb : ∀ α, 0 ≤ a α ∧ a α ≤ 1)
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    (∫ α, realTrace (weightedDensity M a ρ α)) ≤ realTrace ρ := by
  have hu := integral_opticalDensity_trace hρ
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hu
  rw [← hu, ← integral_const_mul]
  apply integral_mono
    ((traceCLM (H := E)).integrable_comp (integrable_weightedDensity ha hb ρ))
    (((traceCLM (H := E)).integrable_comp (integrable_opticalDensity_volume ρ)).const_mul _)
  intro α
  change realTrace ((a α * (Real.pi ^ Fintype.card M)⁻¹) • opticalDensity ρ α) ≤ _
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa using (mul_le_mul_of_nonneg_right (hb α).2
      (show 0 ≤ (Real.pi ^ Fintype.card M)⁻¹ from by positivity)))
    (opticalDensity_positive hρ α).trace_nonneg

end CVQKD.Energy
