import CVQKD.Parallel.SourceReplacement.Output
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Equality of complete classical/Eve outputs when PM is sampled in its native
modulation coordinates, including arbitrary common measurable event processing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- Change Alice's coordinate from X to modulation M, retaining Bob's Y. -/
def recordPreparation (n : ℕ) (p : Parameter) :
    (Outcome n × Outcome n) ≃ᵐ (Outcome n × Outcome n) :=
  (preparationMeasurableEquiv n p).prodCongr (MeasurableEquiv.refl _)

@[simp] theorem recordPreparation_apply (n : ℕ) (p : Parameter) (z : Outcome n × Outcome n) :
    recordPreparation n p z = (preparation n p z.1, z.2) := rfl

@[simp] theorem recordPreparation_symm_apply (n : ℕ) (p : Parameter) (z : Outcome n × Outcome n) :
    (recordPreparation n p).symm z = ((p.val : ℂ)⁻¹ • conjugateRecord n z.1, z.2) := rfl

/-- Ordinary-volume change of variables for the complete record. -/
theorem recordPreparation_map_volume (n : ℕ) (p : Parameter) :
    Measure.map (recordPreparation n p) (volume.prod volume) =
      ENNReal.ofReal ((p.val ^ (2 * n))⁻¹) •
        ((volume : Measure (Outcome n)).prod volume) := by
  have h := Measure.map_prod_map (volume : Measure (Outcome n))
    (volume : Measure (Outcome n)) (preparationMeasurableEquiv n p).measurable
    (measurable_id : Measurable (id : Outcome n → Outcome n))
  change _ = Measure.map (recordPreparation n p) (volume.prod volume) at h
  rw [← h, Measure.map_id]
  change (Measure.map (preparation n p) volume).prod volume = _
  rw [preparation_map_volume, Measure.prod_smul_left]

section Transport
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Exact integrability transfer under a constant positive real Jacobian. -/
theorem integrable_transport_iff (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y)
    {c : ℝ} (hc : 0 < c) (he : Measure.map e μ = ENNReal.ofReal c⁻¹ • ν)
    (f : Y → HermitianTC E) :
    Integrable (fun x => c • f (e x)) μ ↔ Integrable f ν := by
  rw [integrable_fun_smul_iff hc.ne']
  change Integrable (f ∘ e) μ ↔ Integrable f ν
  rw [← integrable_map_equiv e f, he,
    integrable_smul_measure ((ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne') ENNReal.ofReal_ne_top]

omit [CompleteSpace E] in
/-- The project's ambient positive density integral obeys the same exact
coordinate change. The applications below separately establish integrability. -/
theorem densityIntegral_transport (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y)
    {c : ℝ} (hc : 0 < c) (he : Measure.map e μ = ENNReal.ofReal c⁻¹ • ν)
    (f : Y → HermitianTC E) :
    densityIntegral (fun x => c • f (e x)) μ = densityIntegral f ν := by
  have ha : ambientIntegral (fun x => c • f (e x)) μ = ambientIntegral f ν := by
    unfold ambientIntegral
    simp only [map_smul, integral_smul]
    rw [← integral_map_equiv e (fun y => operator (f y)), he, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  simp only [densityIntegral, ha]

end Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- The native Gaussian-modulation joint output is trace-norm integrable. -/
theorem integrable_modulationDensity (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    Integrable (modulationDensity n p A) (volume.prod volume) := by
  apply (integrable_transport_iff (E := E) (c := p.val ^ (2 * n)) (recordPreparation n p) (volume.prod volume)
    (volume.prod volume) (pow_pos p.pos _) (recordPreparation_map_volume n p)
    (modulationDensity n p A)).mp
  simpa only [recordPreparation_apply, ← pmDensity_change] using integrable_pmDensity n p A

omit [SeparableSpace E] in
theorem modulationDensity_positive (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (z : Outcome n × Outcome n) : Positive (modulationDensity n p A z) :=
  (rankOneHermitian_positive _).smul
    (mul_nonneg (gaussianDensity_nonneg n (modulationVariance_pos p) _) (by positivity))

/-- Complete PM output from native modulation coordinates for one processed
classical event; the inverse record is X = conjugate(M)/λ and Y is unchanged. -/
def modulationProcessedEvent (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) : HermitianTC E :=
  densityIntegral (fun z => w ((recordPreparation n p).symm z) • modulationDensity n p A z)
    (volume.prod volume)

omit [SeparableSpace E] in
private theorem weighted_coordinate_identity (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) :
    (fun z => p.val ^ (2 * n) •
      (w ((recordPreparation n p).symm (recordPreparation n p z)) •
        modulationDensity n p A (recordPreparation n p z))) =
      (fun z => w z • pmDensity n p A z) := by
  funext z
  rw [(recordPreparation n p).symm_apply_apply, recordPreparation_apply, pmDensity_change,
    smul_comm]

/-- Every common measurable event has an integrable PM operator density in M,Y. -/
theorem weighted_modulationDensity_integrable (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Integrable (fun z => w ((recordPreparation n p).symm z) • modulationDensity n p A z)
      (volume.prod volume) := by
  apply (integrable_transport_iff (E := E) (c := p.val ^ (2 * n)) (recordPreparation n p) (volume.prod volume)
    (volume.prod volume) (pow_pos p.pos _) (recordPreparation_map_volume n p) _).mp
  rw [weighted_coordinate_identity]
  exact weighted_pmDensity_integrable n p A w hw hw0 hw1

omit [SeparableSpace E] in
set_option maxHeartbeats 800000 in
/-- Exact record/Eve equality using the PM protocol's native Gaussian law.
The event weight may depend on the entire attacked record; no independence of
signals, X/Y, or Eve is assumed. -/
theorem sourceReplacement_nativePM (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) :
    processedEvent n w (rawDensity n (attackedState n p A)) =
      modulationProcessedEvent n p A w := by
  rw [sourceReplacement_density]
  unfold processedEvent modulationProcessedEvent
  calc
    _ = densityIntegral (fun z => p.val ^ (2 * n) •
        (w ((recordPreparation n p).symm (recordPreparation n p z)) •
          modulationDensity n p A (recordPreparation n p z))) (volume.prod volume) :=
      congrArg (fun f => densityIntegral f (volume.prod volume))
        (weighted_coordinate_identity n p A w).symm
    _ = _ := densityIntegral_transport (E := E) (c := p.val ^ (2 * n)) (recordPreparation n p) (volume.prod volume)
      (volume.prod volume) (pow_pos p.pos _) (recordPreparation_map_volume n p)
      (fun z : Outcome n × Outcome n =>
        w ((recordPreparation n p).symm z) • modulationDensity n p A z)

/-- Checked interface for a future protocol theorem: both complete event
operator fields are integrable, and their actual retained-Eve outputs coincide. -/
theorem sourceReplacement_classicalProcessing (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Integrable (fun z => w z • rawDensity n (attackedState n p A) z) (volume.prod volume) ∧
    Integrable (fun z => w ((recordPreparation n p).symm z) • modulationDensity n p A z)
      (volume.prod volume) ∧
    processedEvent n w (rawDensity n (attackedState n p A)) = modulationProcessedEvent n p A w := by
  refine ⟨?_, weighted_modulationDensity_integrable n p A w hw hw0 hw1,
    sourceReplacement_nativePM n p A w⟩
  rw [sourceReplacement_density]
  exact weighted_pmDensity_integrable n p A w hw hw0 hw1

/-- The EB event output is the genuine complete ambient operator integral;
positivity and trace-norm integrability rule out the total-definition fallback. -/
theorem processed_raw_operator (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    operator (processedEvent n w (rawDensity n (attackedState n p A))) =
      ambientIntegral (fun z => w z • rawDensity n (attackedState n p A) z)
        (volume.prod volume) := by
  rw [sourceReplacement_density]
  exact densityIntegral_operator (weighted_pmDensity_integrable n p A w hw hw0 hw1)
    (Filter.Eventually.of_forall fun z => (pmDensity_positive n p A z).smul (hw0 z))

/-- The native PM event output is also the genuine ambient operator integral. -/
theorem modulationProcessedEvent_operator (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    operator (modulationProcessedEvent n p A w) =
      ambientIntegral
        (fun z => w ((recordPreparation n p).symm z) • modulationDensity n p A z)
        (volume.prod volume) :=
  densityIntegral_operator (weighted_modulationDensity_integrable n p A w hw hw0 hw1)
    (Filter.Eventually.of_forall fun z =>
      (modulationDensity_positive n p A z).smul (hw0 _))

/-- Event selection retains its subnormalization in the actual Eve trace. -/
theorem processed_pm_trace (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    realTrace (processedEvent n w (pmDensity n p A)) =
      ∫ z, w z * realTrace (pmDensity n p A z) ∂volume.prod volume := by
  rw [processedEvent, densityIntegral_trace
    (weighted_pmDensity_integrable n p A w hw hw0 hw1)
    (Filter.Eventually.of_forall fun z => (pmDensity_positive n p A z).smul (hw0 z))]
  congr 1
  funext z
  exact realTrace.map_smul _ _

/-- The common processed output is a positive subnormalized Eve state. -/
theorem modulationProcessedEvent_subnormalized (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Positive (modulationProcessedEvent n p A w) ∧
      realTrace (modulationProcessedEvent n p A w) ≤ 1 := by
  have he : modulationProcessedEvent n p A w = processedEvent n w (pmDensity n p A) := by
    rw [← sourceReplacement_nativePM, sourceReplacement_density]
  rw [he]
  refine ⟨processed_pm_positive n p A w hw hw0 hw1, ?_⟩
  rw [processedEvent, densityIntegral_trace
    (weighted_pmDensity_integrable n p A w hw hw0 hw1)
    (Filter.Eventually.of_forall fun z => (pmDensity_positive n p A z).smul (hw0 z))]
  rw [← integral_pmDensity_trace n p A]
  apply integral_mono
    (traceCLM.integrable_comp (weighted_pmDensity_integrable n p A w hw hw0 hw1))
    (traceCLM.integrable_comp (integrable_pmDensity n p A))
  intro z
  change realTrace (w z • pmDensity n p A z) ≤ realTrace (pmDensity n p A z)
  rw [map_smul, smul_eq_mul]
  exact mul_le_of_le_one_left (pmDensity_positive n p A z).trace_nonneg (hw1 z)

/-- In native modulation coordinates the complete trace integrates to exactly one. -/
theorem integral_modulationDensity_trace (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    (∫ z, realTrace (modulationDensity n p A z) ∂volume.prod volume) = 1 := by
  have he := congrArg realTrace (sourceReplacement_nativePM n p A (fun _ => 1))
  simp only [processedEvent, modulationProcessedEvent, one_smul, sourceReplacement_density] at he
  rw [densityIntegral_trace (integrable_pmDensity n p A)
      (Filter.Eventually.of_forall (pmDensity_positive n p A)),
    densityIntegral_trace (integrable_modulationDensity n p A)
      (Filter.Eventually.of_forall (modulationDensity_positive n p A)),
    integral_pmDensity_trace] at he
  exact he.symm

end CVQKD.Parallel.SourceReplacement
