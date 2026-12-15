import CVQKD.Security.ProtocolJoint

/-! Actual abort transcripts in the existing authenticated-message order.
Latent seeds are summed out until sent; no PA seed or key is released on abort.
Verification rejection and box rejection share the same public reject message. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation.ReconciliationProtocol
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol n m r q V)

/-- Bob rejection; C0/S followed by failed ready; or C0/F_ver/S/tag/ready
followed by rejection. The sum constructor records which messages were sent. -/
abbrev AbortTranscript (_P : ReconciliationProtocol n m r q V) :=
  Unit ⊕ ((Announcement n q × Syndrome m) ⊕
    (Announcement n q × V × Syndrome m × VerificationTag r × Unit))

local instance sumSingleton {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] :
    MeasurableSingletonClass (A ⊕ B) where
  measurableSet_singleton x := by
    cases x with
    | inl a =>
      simpa only [Set.image_singleton] using
        (show MeasurableSet (Sum.inl '' ({a} : Set A) : Set (A ⊕ B)) from
          (measurableSet_singleton a).inl_image)
    | inr b =>
      simpa only [Set.image_singleton] using
        (show MeasurableSet (Sum.inr '' ({b} : Set B) : Set (A ⊕ B)) from
          (measurableSet_singleton b).inr_image)

instance abortTranscriptSingleton : MeasurableSingletonClass P.AbortTranscript := by
  dsimp [AbortTranscript]
  infer_instance

/-- Public transcript on a rejected execution. The verification seed is
absent before ready, and the PA seed is absent throughout the abort branch. -/
def abortOutput (z : RawTargets n) (v : V) (xy : Records n) : P.AbortTranscript :=
  if P.bobAccept xy.2 then
    if P.guess z xy = none then
      Sum.inr (Sum.inl (announce n P.divisible q z xy.2, P.syndrome z))
    else
      Sum.inr (Sum.inr (announce n P.divisible q z xy.2, v,
        P.syndrome z, P.verification v z, ()))
  else Sum.inl ()

omit [MeasurableSingletonClass V] in
theorem measurable_abortOutput (z : RawTargets n) (v : V) : Measurable (P.abortOutput z v) := by
  have hc : Measurable (fun xy : Records n => announce n P.divisible q z xy.2) :=
    (measurable_announce n P.divisible q z).comp measurable_snd
  apply Measurable.ite (P.measurableSet_bobAccept.preimage measurable_snd)
  · apply Measurable.ite ((measurableSet_singleton none).preimage (P.measurable_guess z))
    · exact measurable_inr.comp (measurable_inl.comp (hc.prodMk measurable_const))
    · exact measurable_inr.comp (measurable_inr.comp
        (hc.prodMk (measurable_const.prodMk (measurable_const.prodMk
          (measurable_const.prodMk measurable_const)))))
  · exact measurable_const

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem abortOutput_bob_iff (z : RawTargets n) (v : V) (xy : Records n) :
    P.abortOutput z v xy = Sum.inl () ↔ ¬ P.bobAccept xy.2 := by
  unfold abortOutput
  by_cases hb : P.bobAccept xy.2
  · simp only [hb, ite_true]
    split_ifs <;> simp
  · simp [hb]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem abortOutput_decoder_iff (z : RawTargets n) (v : V) (xy : Records n)
    (c : Announcement n q) (s : Syndrome m) :
    P.abortOutput z v xy = Sum.inr (Sum.inl (c,s)) ↔
      P.bobAccept xy.2 ∧ P.guess z xy = none ∧
        announce n P.divisible q z xy.2 = c ∧ P.syndrome z = s := by
  unfold abortOutput
  by_cases hb : P.bobAccept xy.2 <;> by_cases hg : P.guess z xy = none <;>
    simp [hb, hg]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- After ready, only the actual messages and rejection are public; the
private reason for rejection is absent from this equivalence. -/
theorem abortOutput_ready_iff (z : RawTargets n) (v : V) (xy : Records n)
    (c : Announcement n q) (f : V) (s : Syndrome m) (tag : VerificationTag r) :
    P.abortOutput z v xy = Sum.inr (Sum.inr (c,f,s,tag,())) ↔
      P.bobAccept xy.2 ∧ P.guess z xy ≠ none ∧
        announce n P.divisible q z xy.2 = c ∧ v = f ∧
          P.syndrome z = s ∧ P.verification v z = tag := by
  unfold abortOutput
  by_cases hb : P.bobAccept xy.2 <;> by_cases hg : P.guess z xy = none <;>
    simp [hb, hg]

/-- Actual abort kernel, preserving the complete transcript that was sent. -/
def abortKernel : FiniteClassicalKernel (Records n) P.AbortTranscript :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.abortOutput a.1 a.2)
    (fun a => P.measurable_abortOutput a.1 a.2)
    (fun a => {xy | P.accepted a.1 a.2 xy}ᶜ)
    (fun a => (P.measurableSet_accepted a.1 a.2).compl)

/-- Early Bob rejection discards both latent seeds; its actual weight is one. -/
theorem abortKernel_bob_weight (xy : Records n) :
    P.abortKernel.weight (Sum.inl ()) xy = if P.bobAccept xy.2 then 0 else 1 := by
  simp only [abortKernel, randomizedSelectionKernel, Set.mem_compl_iff,
    Set.mem_ofPred_eq, P.abortOutput_bob_iff]
  by_cases hb : P.bobAccept xy.2
  · simp [hb]
  · have ha (a : RawTargets n × V) : ¬ P.accepted a.1 a.2 xy := fun h => hb h.1
    simp only [hb, ha, not_false_eq_true, and_self, ite_true]
    exact P.jointSeedProbability_sum

/-- Decoder failure happens before the verification seed is sent. Summing the
latent independent verification seed gives exactly the actual early transcript. -/
theorem abortKernel_decoder_weight (xy : Records n) (c : Announcement n q) (s : Syndrome m) :
    P.abortKernel.weight (Sum.inr (Sum.inl (c,s))) xy =
      ∑ z, if P.bobAccept xy.2 ∧ P.guess z xy = none ∧
        announce n P.divisible q z xy.2 = c ∧ P.syndrome z = s
        then ((2 : ℝ) ^ (2*n))⁻¹ else 0 := by
  have he (z : RawTargets n) (v : V) :
      (¬ P.accepted z v xy ∧ P.abortOutput z v xy = Sum.inr (Sum.inl (c,s))) ↔
      P.bobAccept xy.2 ∧ P.guess z xy = none ∧
        announce n P.divisible q z xy.2 = c ∧ P.syndrome z = s := by
    rw [P.abortOutput_decoder_iff]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      rintro ⟨_,zhat,hg,_,_⟩
      rw [h.2.1] at hg
      cases hg
  simp only [abortKernel, randomizedSelectionKernel, Set.mem_compl_iff,
    Set.mem_ofPred_eq, he, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hc : P.bobAccept xy.2 ∧ P.guess z xy = none ∧
      announce n P.divisible q z xy.2 = c ∧ P.syndrome z = s
  · simp [hc, jointSeedProbability, ← Finset.mul_sum, P.seed_sum]
  · simp [hc]

/-- Accepted and actual abort weights exhaust every input record. -/
theorem accepted_abort_total_weight (xy : Records n) :
    (∑ i, P.acceptedKernel.weight i xy) + (∑ j, P.abortKernel.weight j xy) = 1 := by
  simp only [acceptedKernel, abortKernel, randomizedSelectionKernel_total_weight,
    Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [← Finset.sum_add_distrib]
  have he (a : RawTargets n × V) :
      (if P.accepted a.1 a.2 xy then P.jointSeedProbability a else 0) +
      (if ¬ P.accepted a.1 a.2 xy then P.jointSeedProbability a else 0) =
        P.jointSeedProbability a := by
    by_cases ha : P.accepted a.1 a.2 xy <;> simp [ha]
  simp only [he]
  exact P.jointSeedProbability_sum

end CVQKD.Parallel.Reconciliation.ReconciliationProtocol
