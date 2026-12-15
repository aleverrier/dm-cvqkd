import CVQKD.Heterodyne.RetainedResolution
import CVQKD.TraceClass.TraceNormSandwichContinuity
import CVQKD.TraceClass.TraceNormSandwich
import CVQKD.TraceClass.OutputAction
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The literal ordinary heterodyne output density, retaining the entire Eve
Hilbert space and both honest continuous records. Acceptance is subnormalized. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Ordinary-volume heterodyne density, with the literal retained optical bra. -/
def rawDensity (n : ℕ) (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E))
    (z : Outcome n × Outcome n) : HermitianTC E :=
  ((Real.pi ^ (2 * n))⁻¹ : ℝ) •
    sandwichMap (eveBra (opticalCoherent (recordAmplitude n z.1 z.2))) ρ

/-- Acceptance keeps its probability mass; the accepted operator is not renormalized. -/
def acceptedDensity (n : ℕ) (A : Set (Outcome n × Outcome n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Outcome n × Outcome n → HermitianTC E := A.indicator (rawDensity n ρ)

/-- At a fixed record the density is a bounded positive real linear map. -/
def rawDensityCLM (n : ℕ) (z : Outcome n × Outcome n) :
    HermitianTC (EveSpace (Occupation (ABModes n)) E) →L[ℝ] HermitianTC E :=
  ((Real.pi ^ (2 * n))⁻¹ : ℝ) •
    sandwichCLM (eveBra (opticalCoherent (recordAmplitude n z.1 z.2)))

@[simp] theorem rawDensityCLM_apply (n : ℕ) (z : Outcome n × Outcome n)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    rawDensityCLM n z ρ = rawDensity n ρ z := rfl

@[simp] theorem rawDensity_add (n : ℕ)
    (ρ σ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    rawDensity n (ρ + σ) z = rawDensity n ρ z + rawDensity n σ z :=
  (rawDensityCLM n z).map_add ρ σ

@[simp] theorem rawDensity_sub (n : ℕ)
    (ρ σ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    rawDensity n (ρ - σ) z = rawDensity n ρ z - rawDensity n σ z :=
  (rawDensityCLM n z).map_sub ρ σ

@[simp] theorem rawDensity_smul (n : ℕ) (c : ℝ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    rawDensity n (c • ρ) z = c • rawDensity n ρ z :=
  (rawDensityCLM n z).map_smul c ρ

@[simp] theorem acceptedDensity_sub (n : ℕ) (A : Set (Outcome n × Outcome n))
    (ρ σ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    acceptedDensity n A (ρ - σ) z = acceptedDensity n A ρ z - acceptedDensity n A σ z := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, rawDensity_sub]
  · simp only [acceptedDensity, Set.indicator_of_notMem hz, sub_self]

theorem rawDensity_operator (n : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    operator (rawDensity n ρ z) = ((Real.pi ^ (2 * n))⁻¹ : ℝ) •
      sandwich (eveBra (opticalCoherent (recordAmplitude n z.1 z.2))) (operator ρ) := by
  simp only [rawDensity, map_smul, sandwichMap_operator]

theorem rawDensity_positive (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (z : Outcome n × Outcome n) : Positive (rawDensity n ρ z) :=
  (sandwichMap_positive _ hρ).smul (by positivity)

theorem acceptedDensity_positive (n : ℕ) (A : Set (Outcome n × Outcome n))
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (z : Outcome n × Outcome n) : Positive (acceptedDensity n A ρ z) := by
  by_cases hz : z ∈ A
  · simpa only [acceptedDensity, Set.indicator_of_mem hz] using rawDensity_positive n hρ z
  · simpa only [acceptedDensity, Set.indicator_of_notMem hz] using positive_zero (H := E)

/-- The literal finite ancillary amplification of the ordinary density map. -/
def rawDensityAmplification (n : ℕ) (L : Type*) [Fintype L]
    (ρ : HermitianTC (Blocks L (EveSpace (Occupation (ABModes n)) E)))
    (z : Outcome n × Outcome n) : HermitianTC (Blocks L E) :=
  ((Real.pi ^ (2 * n))⁻¹ : ℝ) • sandwichMap
    (onOutput (eveBra (opticalCoherent (recordAmplitude n z.1 z.2)))) ρ

/-- Every ancillary block undergoes exactly the original optical sandwich. -/
theorem rawDensityAmplification_block (n : ℕ) (L : Type*) [Fintype L]
    (ρ : HermitianTC (Blocks L (EveSpace (Occupation (ABModes n)) E)))
    (z : Outcome n × Outcome n) (a b : L) :
    block (toTC (rawDensityAmplification n L ρ z)) a b =
      ((Real.pi ^ (2 * n))⁻¹ : ℝ) • crossMap
        (eveBra (opticalCoherent (recordAmplitude n z.1 z.2)))
        (eveBra (opticalCoherent (recordAmplitude n z.1 z.2))) (block (toTC ρ) a b) := by
  change block (toTC (((Real.pi ^ (2 * n))⁻¹ : ℝ) • sandwichMap _ ρ)) a b = _
  rw [toTC.map_smul]
  change ((crossMap (coord (F := E) a) (coord (F := E) b)).restrictScalars ℝ)
    (((Real.pi ^ (2 * n))⁻¹ : ℝ) • toTC (sandwichMap _ ρ)) = _
  rw [LinearMap.map_smul]
  congr 1
  exact block_outputCross _ _ _ _ _

/-- Complete positivity: all finite ancillary sizes preserve positivity, with
the block action identified in `rawDensityAmplification_block`. -/
theorem rawDensity_completelyPositive (n : ℕ) (L : Type*) [Fintype L]
    {ρ : HermitianTC (Blocks L (EveSpace (Occupation (ABModes n)) E))}
    (hρ : Positive ρ) (z : Outcome n × Outcome n) :
    Positive (rawDensityAmplification n L ρ z) :=
  (sandwichMap_positive _ hρ).smul (by positivity)

/-- Acceptance acts identically at every finite ancillary size. -/
def acceptedDensityAmplification (n : ℕ) (A : Set (Outcome n × Outcome n))
    (L : Type*) [Fintype L]
    (ρ : HermitianTC (Blocks L (EveSpace (Occupation (ABModes n)) E))) :
    Outcome n × Outcome n → HermitianTC (Blocks L E) :=
  A.indicator (rawDensityAmplification n L ρ)

theorem acceptedDensity_completelyPositive (n : ℕ) (A : Set (Outcome n × Outcome n))
    (L : Type*) [Fintype L]
    {ρ : HermitianTC (Blocks L (EveSpace (Occupation (ABModes n)) E))}
    (hρ : Positive ρ) (z : Outcome n × Outcome n) :
    Positive (acceptedDensityAmplification n A L ρ z) := by
  by_cases hz : z ∈ A
  · simpa only [acceptedDensityAmplification, Set.indicator_of_mem hz] using
      rawDensity_completelyPositive n L hρ z
  · simpa only [acceptedDensityAmplification, Set.indicator_of_notMem hz] using
      positive_zero (H := Blocks L E)

/-- Continuity is in the genuine Hermitian trace norm on the retained output. -/
theorem continuous_rawDensity (n : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Continuous (rawDensity n ρ) :=
  ((continuous_sandwichMap ρ).comp
    (continuous_opticalBra.comp (continuous_recordAmplitude n))).const_smul
      ((Real.pi ^ (2 * n))⁻¹ : ℝ)

set_option maxHeartbeats 800000 in
/-- Joint continuity in the input trace norm and ordinary honest records. -/
theorem continuous_rawDensity_joint (n : ℕ) :
    Continuous (fun p : HermitianTC (EveSpace (Occupation (ABModes n)) E) ×
      (Outcome n × Outcome n) => rawDensity n p.1 p.2) := by
  let H := EveSpace (Occupation (ABModes n)) E
  have hb : Continuous (fun p : HermitianTC H × (Outcome n × Outcome n) =>
      eveBra (E := E) (opticalCoherent (recordAmplitude n p.2.1 p.2.2))) :=
    (continuous_opticalBra.comp (continuous_recordAmplitude n)).comp continuous_snd
  have hp : Continuous (fun p : HermitianTC H × (Outcome n × Outcome n) =>
      (eveBra (E := E) (opticalCoherent (recordAmplitude n p.2.1 p.2.2)), p.1)) :=
    hb.prodMk continuous_fst
  have hh := (continuous_sandwichMap_joint (H := H) (G := E)).comp hp
  exact hh.const_smul ((Real.pi ^ (2 * n))⁻¹ : ℝ)

theorem stronglyMeasurable_rawDensity (n : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    StronglyMeasurable (rawDensity n ρ) := (continuous_rawDensity n ρ).stronglyMeasurable

theorem stronglyMeasurable_acceptedDensity (n : ℕ)
    {A : Set (Outcome n × Outcome n)} (hA : MeasurableSet A)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    StronglyMeasurable (acceptedDensity n A ρ) :=
  (stronglyMeasurable_rawDensity n ρ).indicator hA

set_option maxHeartbeats 800000 in
/-- Exact covariance of the actual uncut optical density in both records. -/
theorem rawDensity_covariance (n : ℕ) (U : ModeUnitary n)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    rawDensity n (sandwichMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap ρ) z =
      rawDensity n ρ ((recordAction n U).symm z) := by
  have hb := eveBra_record_covariance (E := E) n U
    ((recordAction n U).symm z).1 ((recordAction n U).symm z).2
  have hz : (outcomeAction n U ((recordAction n U).symm z).1,
      outcomeAction n U ((recordAction n U).symm z).2) = z :=
    (recordAction n U).apply_symm_apply z
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  dsimp only at hx hy
  rw [hx, hy] at hb
  simp only [rawDensity, sandwichMap_comp, hb]

/-- Acceptance adds only the specified invariance premise to physical covariance. -/
theorem acceptedDensity_covariance (n : ℕ) (U : ModeUnitary n)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ z, z ∈ A ↔ (recordAction n U).symm z ∈ A)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    acceptedDensity n A
      (sandwichMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap ρ) z =
      acceptedDensity n A ρ ((recordAction n U).symm z) := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz,
      Set.indicator_of_mem ((hA z).mp hz), rawDensity_covariance]
  · simp only [acceptedDensity, Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (mt (hA z).mpr hz)]

variable [SeparableSpace E]

/-- Full retained-state normalization, proved by square-root columns and scalar
Tonelli. No operator-valued integral of coherent projectors is used. -/
theorem lintegral_rawDensity_trace (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    (∫⁻ z : Outcome n × Outcome n, ENNReal.ofReal (realTrace (rawDensity n ρ z))
      ∂volume.prod volume) = ENNReal.ofReal (realTrace ρ) := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ)
    (E := EveSpace (Occupation (ABModes n)) E)
  let v : κ → EveSpace (Occupation (ABModes n)) E := fun i => CFC.sqrt (operator ρ) (b i)
  let s : Set κ := Function.support (fun i => ‖v i‖ ^ 2)
  have hs : s.Countable := (positive_hasSum_sqrt_columns b hρ).summable.countable_support
  let : Countable s := hs.to_subtype
  have hzero {i : κ} (hi : i ∉ s) : v i = 0 := by
    have hh : ‖v i‖ ^ 2 = 0 := by simpa only [s, Function.mem_support, not_not] using hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  have hcolumns : HasSum (fun i : s => ‖v i‖ ^ 2) (realTrace ρ) :=
    (hasSum_subtype_iff_of_support_subset (by exact Set.Subset.rfl)).mpr
      (positive_hasSum_sqrt_columns b hρ)
  have hfield (z : Outcome n × Outcome n) :
      HasSum (fun i : s => (Real.pi ^ (2 * n))⁻¹ *
          ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (v i)‖ ^ 2)
        (realTrace (rawDensity n ρ z)) := by
    have hh := positive_hasSum_sandwich_trace b hρ
      (eveBra (opticalCoherent (recordAmplitude n z.1 z.2)))
    have hsupport : Function.support (fun i : κ =>
        ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (v i)‖ ^ 2) ⊆ s := by
      intro i hi
      by_contra his
      have hv := hzero his
      exact hi (by simp [hv])
    have hh' := (hasSum_subtype_iff_of_support_subset hsupport).mpr hh
    simpa only [rawDensity, map_smul, smul_eq_mul, Function.comp_apply] using
      hh'.mul_left ((Real.pi ^ (2 * n))⁻¹)
  have hpoint (z : Outcome n × Outcome n) :
      ENNReal.ofReal (realTrace (rawDensity n ρ z)) = ∑' i : s,
        ENNReal.ofReal ((Real.pi ^ (2 * n))⁻¹ *
          ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (v i)‖ ^ 2) := by
    rw [← (hfield z).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (hfield z).summable]
  simp_rw [hpoint]
  rw [lintegral_tsum (fun i => ?_)]
  · calc
      _ = ∑' i : s, ENNReal.ofReal (‖v i‖ ^ 2) := by
        apply tsum_congr
        intro i
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrable_recorded_opticalBra_norm_sq n (v i)).const_mul _)
          (Eventually.of_forall (fun _ => by positivity)), integral_const_mul,
          integral_recorded_opticalBra_norm_sq, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), one_mul]
      _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        hcolumns.summable, hcolumns.tsum_eq]
  · exact (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (((continuous_opticalBra_apply (v i)).comp (continuous_recordAmplitude n)).norm.pow 2))).measurable.aemeasurable

theorem integrable_rawDensity_trace (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    Integrable (fun z => realTrace (rawDensity n ρ z)) (volume.prod volume) := by
  refine ⟨((traceCLM (H := E)).continuous.comp
    (continuous_rawDensity n ρ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg ((rawDensity_positive n hρ _).trace_nonneg)]
  rw [lintegral_rawDensity_trace n hρ]
  exact ENNReal.ofReal_lt_top

/-- The actual heterodyne density has exactly the input trace. -/
theorem integral_rawDensity_trace (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    (∫ z, realTrace (rawDensity n ρ z) ∂volume.prod volume) = realTrace ρ := by
  have h := lintegral_rawDensity_trace n hρ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rawDensity_trace n hρ)
    (Eventually.of_forall (fun z => (rawDensity_positive n hρ z).trace_nonneg))] at h
  have hh := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg
    (fun z => (rawDensity_positive n hρ z).trace_nonneg)),
    ENNReal.toReal_ofReal hρ.trace_nonneg] using hh

theorem integrable_rawDensity_of_positive (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    Integrable (rawDensity n ρ) (volume.prod volume) := by
  apply (integrable_rawDensity_trace n hρ).mono'
    (stronglyMeasurable_rawDensity n ρ).aestronglyMeasurable
  exact Eventually.of_forall (fun z => (rawDensity_positive n hρ z).traceNorm_eq.le)

/-- Trace-norm integrability also holds for every Hermitian input difference. -/
theorem integrable_rawDensity (n : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Integrable (rawDensity n ρ) (volume.prod volume) := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := positive_decomposition ρ
  have h := (integrable_rawDensity_of_positive n hP).sub
    (integrable_rawDensity_of_positive n hQ)
  exact h.congr (Eventually.of_forall (fun z => (rawDensity_sub n P Q z).symm))

theorem integrable_acceptedDensity (n : ℕ)
    {A : Set (Outcome n × Outcome n)} (hA : MeasurableSet A)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Integrable (acceptedDensity n A ρ) (volume.prod volume) :=
  (integrable_rawDensity n ρ).indicator hA

omit [SeparableSpace E] in
theorem acceptedDensity_trace_le (n : ℕ) (A : Set (Outcome n × Outcome n))
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (z : Outcome n × Outcome n) :
    realTrace (acceptedDensity n A ρ z) ≤ realTrace (rawDensity n ρ z) := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, le_refl]
  · simpa only [acceptedDensity, Set.indicator_of_notMem hz, map_zero] using
      (rawDensity_positive n hρ z).trace_nonneg

/-- Acceptance can only reduce the original mass, with no normalization step. -/
theorem integral_acceptedDensity_trace_le (n : ℕ)
    {A : Set (Outcome n × Outcome n)} (hA : MeasurableSet A)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    (∫ z, realTrace (acceptedDensity n A ρ z) ∂volume.prod volume) ≤ realTrace ρ := by
  rw [← integral_rawDensity_trace n hρ]
  exact integral_mono ((traceCLM (H := E)).integrable_comp (integrable_acceptedDensity n hA ρ))
    (integrable_rawDensity_trace n hρ) (acceptedDensity_trace_le n A hρ)

/-- The full honest-record measurement contracts every Hermitian input
difference in its integrated trace norm, including unrestricted separable Eve. -/
theorem integral_rawDensity_norm_le (n : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    (∫ z, ‖rawDensity n ρ z‖ ∂volume.prod volume) ≤ ‖ρ‖ := by
  apply le_traceNorm
  intro P Q hP hQ hρ
  have hintP := integrable_rawDensity_trace n hP
  have hintQ := integrable_rawDensity_trace n hQ
  calc
    _ ≤ ∫ z, (realTrace (rawDensity n P z) + realTrace (rawDensity n Q z))
        ∂volume.prod volume := by
      apply integral_mono (integrable_rawDensity n ρ).norm (hintP.add hintQ)
      intro z
      change ‖rawDensity n ρ z‖ ≤ realTrace (rawDensity n P z) + realTrace (rawDensity n Q z)
      rw [hρ, rawDensity_sub]
      exact (norm_sub_le _ _).trans_eq (congrArg₂ (· + ·)
        (rawDensity_positive n hP z).traceNorm_eq (rawDensity_positive n hQ z).traceNorm_eq)
    _ = _ := by rw [integral_add hintP hintQ, integral_rawDensity_trace n hP,
      integral_rawDensity_trace n hQ]

/-- The specified acceptance operation also contracts integrated trace norm. -/
theorem integral_acceptedDensity_norm_le (n : ℕ)
    {A : Set (Outcome n × Outcome n)} (hA : MeasurableSet A)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    (∫ z, ‖acceptedDensity n A ρ z‖ ∂volume.prod volume) ≤ ‖ρ‖ := by
  apply le_trans _ (integral_rawDensity_norm_le n ρ)
  apply integral_mono (integrable_acceptedDensity n hA ρ).norm (integrable_rawDensity n ρ).norm
  intro z
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, le_refl]
  · simpa only [acceptedDensity, Set.indicator_of_notMem hz, norm_zero] using norm_nonneg (rawDensity n ρ z)

end CVQKD.Heterodyne
