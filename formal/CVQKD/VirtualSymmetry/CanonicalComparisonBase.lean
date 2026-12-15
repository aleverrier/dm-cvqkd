import CVQKD.VirtualSymmetry.Definitions
import CVQKD.VirtualSymmetry.CompressionIntegral
import CVQKD.TraceClass.DensityOrder
import Mathlib.Analysis.Normed.Operator.Mul

/-! Full coherent-mixture and retained-measurement interfaces used by the
canonical Gaussian comparison. The coherent family is never projected. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal Classical
open MeasureTheory TopologicalSpace Filter

namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {H G X : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [MeasurableSpace X] {μ : Measure X}

theorem continuous_rankOneHermitian : Continuous (rankOneHermitian : H → HermitianTC H) := by
  have h := (continuous_sandwichMap (rankOneHermitian (1 : ℂ))).comp
    (toSpanSingletonLIE ℂ H).continuous
  have he (x : H) : sandwichMap (toSpanSingleton ℂ x) (rankOneHermitian (1 : ℂ)) =
      rankOneHermitian x := by rw [sandwichMap_rankOneHermitian]; simp
  simpa only [Function.comp_def, toSpanSingletonLIE_apply, he] using h

omit [CompleteSpace H] in
@[simp] theorem densityIntegral_zero (μ : Measure X) :
    densityIntegral (fun _ : X => (0 : HermitianTC H)) μ = 0 := by
  apply operator_injective
  simp [densityIntegral, ambientIntegral, operator]
  rfl

end CVQKD.TraceClass.HermitianTC

namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

instance recordMeasure_sigmaFinite (n : ℕ) : SigmaFinite (recordMeasure n) :=
  inferInstanceAs (SigmaFinite ((volume : Measure (Outcome n)).prod volume))

theorem physicalToEve_trace (n : ℕ) (T : HermitianTC (PhysicalSpace n)) :
    realTrace (physicalToEve n T) = realTrace T := by
  exact congrArg Complex.re
    (trace_isometry (physicalEveEquiv n).toLinearIsometry (toTC T))

theorem photonCompressionCLM_positive (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)
    {T : HermitianTC (Space M)} (hT : Positive T) : Positive (photonCompressionCLM M K T) :=
  photonCompression_positive M K (toTC T) hT

theorem photonCompressionCLM_trace (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)
    (T : HermitianTC (Space M)) : realTrace (photonCompressionCLM M K T) = realTrace T :=
  congrArg Complex.re (photonCompression_trace M K (toTC T))

theorem componentInput_positive (n : ℕ) (Λ : ParameterMatrix) :
    Positive (componentInput n Λ) := physicalToEve_positive n (rankOneHermitian_positive _)

theorem componentInput_trace (n : ℕ) (Λ : ParameterMatrix) :
    realTrace (componentInput n Λ) = ‖normalizedCoherent n Λ‖ ^ 2 := by
  rw [componentInput, physicalToEve_trace, rankOneHermitian_trace]

theorem componentDensity_positive (n : ℕ) (A : Set (Records n))
    (Λ : ParameterMatrix) (z : Records n) : Positive (componentDensity n A Λ z) :=
  acceptedDensity_positive n A (componentInput_positive n Λ) z

theorem normalizedMeasure_probability (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) : IsProbabilityMeasure (normalizedMeasure n η) :=
  normalizedMeasure_probability_of_mass n hn hη0 hη1 (truncatedMeasure_univ hn hη0.le hη1)

theorem ae_norm_fullCoherent (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1) :
    ∀ᵐ Λ ∂normalizedMeasure n η, ‖normalizedCoherent n Λ‖ = 1 :=
  Measure.ae_smul_measure (ae_norm_normalizedCoherent n (by omega) hη1)
    ((ENNReal.ofReal (normalizingMass n η))⁻¹)

theorem aestronglyMeasurable_fullCoherent (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1) :
    AEStronglyMeasurable (normalizedCoherent n) (normalizedMeasure n η) :=
  (aestronglyMeasurable_normalizedCoherent n (by omega) hη1).smul_measure _

theorem integrable_fullCoherentHermitian (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (fun Λ => rankOneHermitian (normalizedCoherent n Λ)) (normalizedMeasure n η) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  apply (integrable_const (1 : ℝ)).mono'
    (continuous_rankOneHermitian.comp_aestronglyMeasurable
      (aestronglyMeasurable_fullCoherent n hn hη1))
  filter_upwards [ae_norm_fullCoherent n hn hη1] with Λ hΛ
  simp only [rankOneHermitian_norm, hΛ, one_pow, le_refl]

theorem integrable_componentInput (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (componentInput n) (normalizedMeasure n η) :=
  (physicalToEve n).integrable_comp (integrable_fullCoherentHermitian n hn hη0 hη1)

/-- The full normalized Gaussian operator is the positive trace-norm mixture
of the original full coherent states, identified in ambient bounded operators. -/
theorem fullCoherent_densityIntegral_operator (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    operator (densityIntegral (fun Λ => rankOneHermitian (normalizedCoherent n Λ))
      (normalizedMeasure n η)) = normalizedOperator n η := by
  rw [densityIntegral_operator (integrable_fullCoherentHermitian n hn hη0 hη1)
    (Eventually.of_forall (fun _ => rankOneHermitian_positive _)),
    normalizedOperator_eq_full_mixture n hn hη0 hη1]
  rfl

/-- Regrouping into AB and the full canonical copy commutes with the mixture. -/
theorem componentInput_densityIntegral (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    densityIntegral (componentInput n) (normalizedMeasure n η) =
      physicalToEve n (densityIntegral (fun Λ => rankOneHermitian (normalizedCoherent n Λ))
        (normalizedMeasure n η)) := by
  exact (sandwich_densityIntegral
    (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
    (integrable_fullCoherentHermitian n hn hη0 hη1)
    (Eventually.of_forall (fun _ => rankOneHermitian_positive _))).symm

section Measurement
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem rawDensity_densityIntegral (n : ℕ)
    {f : X → HermitianTC (EveSpace (Occupation (ABModes n)) E)}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) (z : Records n) :
    rawDensity n (densityIntegral f μ) z = densityIntegral (fun x => rawDensity n (f x) z) μ := by
  have hi : Integrable (fun x => sandwichMap
      (eveBra (E := E) (opticalCoherent (recordAmplitude n z.1 z.2))) (f x)) μ :=
    (sandwichCLM (eveBra (E := E) (opticalCoherent (recordAmplitude n z.1 z.2)))).integrable_comp hf
  have hq := hp.mono (fun _ h => sandwichMap_positive
    (eveBra (E := E) (opticalCoherent (recordAmplitude n z.1 z.2))) h)
  simp only [rawDensity]
  rw [sandwich_densityIntegral _ hf hp]
  exact (densityIntegral_smul hi hq (by positivity)).symm

theorem acceptedDensity_densityIntegral (n : ℕ) (A : Set (Records n))
    {f : X → HermitianTC (EveSpace (Occupation (ABModes n)) E)}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) (z : Records n) :
    acceptedDensity n A (densityIntegral f μ) z =
      densityIntegral (fun x => acceptedDensity n A (f x) z) μ := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, rawDensity_densityIntegral n hf hp]
  · simp only [acceptedDensity, Set.indicator_of_notMem hz, densityIntegral_zero]

omit [SeparableSpace E] in
theorem integrable_acceptedDensity_parameter (n : ℕ) (A : Set (Records n))
    {f : X → HermitianTC (EveSpace (Occupation (ABModes n)) E)}
    (hf : Integrable f μ) (z : Records n) :
    Integrable (fun x => acceptedDensity n A (f x) z) μ := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz]
    exact (rawDensityCLM n z).integrable_comp hf
  · simp only [acceptedDensity, Set.indicator_of_notMem hz]
    exact integrable_zero _ _ _

end Measurement

theorem componentDensity_integrable_records (n : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) (Λ : ParameterMatrix) :
    Integrable (componentDensity n A Λ) (recordMeasure n) :=
  integrable_acceptedDensity n hA (componentInput n Λ)

theorem componentDensity_mass_le (n : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) (Λ : ParameterMatrix) :
    (∫ z, realTrace (componentDensity n A Λ z) ∂recordMeasure n) ≤
      ‖normalizedCoherent n Λ‖ ^ 2 := by
  simpa only [componentDensity, componentInput_trace, recordMeasure] using
    integral_acceptedDensity_trace_le n hA (componentInput_positive n Λ)

set_option maxHeartbeats 800000 in
theorem componentDensity_aestronglyMeasurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Records n => componentDensity n A p.1 p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  have hparam := (integrable_componentInput n hn hη0 hη1).aestronglyMeasurable.comp_fst
    (ν := recordMeasure n)
  have hz := (continuous_id : Continuous (fun z : Records n => z)).aestronglyMeasurable.comp_snd
    (μ := normalizedMeasure n η) (ν := recordMeasure n)
  have hm := (continuous_rawDensity_joint n).comp_aestronglyMeasurable (hparam.prodMk hz)
  have hms := hm.indicator (hA.preimage measurable_snd)
  convert hms using 1
  funext p
  by_cases hp : p.2 ∈ A
  · simp only [componentDensity, acceptedDensity, Set.indicator_of_mem hp,
      Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' A from hp)]
    rfl
  · simp only [componentDensity, acceptedDensity, Set.indicator_of_notMem hp,
      Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' A from hp)]

/-- Joint trace-norm integrability follows from actual component normalization
and accepted mass bounds on the probability parameter domain. -/
theorem componentDensity_integrable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    Integrable (fun p : ParameterMatrix × Records n => componentDensity n A p.1 p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hm := componentDensity_aestronglyMeasurable_joint n hn hη0 hη1 hA
  apply (integrable_prod_iff hm).mpr
  refine ⟨Eventually.of_forall (componentDensity_integrable_records n hA), ?_⟩
  apply (integrable_const (1 : ℝ)).mono' hm.norm.integral_prod_right'
  filter_upwards [ae_norm_fullCoherent n hn hη1] with Λ hΛ
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  calc
    _ = ∫ z, realTrace (componentDensity n A Λ z) ∂recordMeasure n := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => (componentDensity_positive n A Λ z).traceNorm_eq)
    _ ≤ ‖normalizedCoherent n Λ‖ ^ 2 := componentDensity_mass_le n hA Λ
    _ = 1 := by rw [hΛ, one_pow]

end CVQKD.VirtualSymmetry
