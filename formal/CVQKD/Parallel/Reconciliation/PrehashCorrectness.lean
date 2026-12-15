import CVQKD.Parallel.Reconciliation.PrehashVerification
import CVQKD.Parallel.Reconciliation.ProtocolKernel

/-! Incorrect reconciliation for the actual fixed protocol. Its independent
verification seed is sampled after the Option-valued guess, and the actual
certified-box/Bob acceptance may depend arbitrarily on the full records.
No independence of decoding and parameter estimation is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
namespace ReconciliationProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : ReconciliationProtocol n m r q F)

/-- Exactly the actual final acceptance predicate, viewed as a scalar mask. -/
def actualAcceptanceWeight (z : RawTargets n) (f : F) (xy : Records n) : ℝ :=
  if P.accepted z f xy then 1 else 0

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem actualAcceptanceWeight_measurable (z : RawTargets n) (f : F) :
    Measurable (P.actualAcceptanceWeight z f) :=
  Measurable.ite (P.measurableSet_accepted z f) measurable_const measurable_const

set_option linter.unusedSectionVars false in
theorem actualAcceptanceWeight_nonneg (z : RawTargets n) (f : F) (xy : Records n) :
    0 ≤ P.actualAcceptanceWeight z f xy := by
  unfold actualAcceptanceWeight
  split_ifs <;> norm_num

set_option linter.unusedSectionVars false in
theorem actualAcceptanceWeight_le_one (z : RawTargets n) (f : F) (xy : Records n) :
    P.actualAcceptanceWeight z f xy ≤ 1 := by
  unfold actualAcceptanceWeight
  split_ifs <;> norm_num

set_option linter.unusedSectionVars false in
/-- Actual incorrect accepted verification is exactly the generic collision
restriction, with a guess that has no verification-seed argument. -/
theorem actualBadWeight_eq (z : RawTargets n) (f : F) (xy : Records n) :
    verificationBadWeight P.seedProbability (fun _ : Records n => z) (P.guess z)
      P.verification (P.actualAcceptanceWeight z) f xy =
        if P.accepted z f xy ∧ P.guess z xy ≠ some z then P.seedProbability f else 0 := by
  by_cases ha : P.accepted z f xy
  · have haccept := ha
    obtain ⟨hb, zhat, hg, hv, hc⟩ := ha
    by_cases hz : z = zhat
    · subst zhat
      simp [verificationBadWeight, wrongVerificationSet, hg, haccept]
    · have hgneq : P.guess z xy ≠ some z := by
        rw [hg]
        simpa only [ne_eq, Option.some.injEq] using Ne.symm hz
      have hwrong : xy ∈ wrongVerificationSet (fun _ : Records n => z) (P.guess z)
          P.verification f := ⟨zhat, hg, hz, hv.symm⟩
      simp [verificationBadWeight, actualAcceptanceWeight, Set.indicator_of_mem hwrong, haccept, hgneq]
  · by_cases hwrong : xy ∈ wrongVerificationSet (fun _ : Records n => z) (P.guess z)
        P.verification f <;> simp [verificationBadWeight, actualAcceptanceWeight, ha, hwrong]

/-- At each complete record, average the two-universal bound over fresh
uniform raw targets. The resulting actual bad-output weight is ≤2^(-r_ver). -/
theorem badKernel_total_le (xy : Records n) :
    (∑ i, P.badKernel.weight i xy) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  change (∑ i, (randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.output a.1 a.2) (fun a => P.measurable_output a.1 a.2)
    (fun a => {p | P.accepted a.1 a.2 p ∧ P.guess a.1 p ≠ some a.1})
    (fun a => (P.measurableSet_accepted a.1 a.2).inter
      (((measurableSet_singleton (some a.1)).preimage (P.measurable_guess a.1)).compl))).weight i xy) ≤ _
  rw [randomizedSelectionKernel_total_weight, Fintype.sum_prod_type]
  let u : ℝ := ((2 : ℝ) ^ (2*n))⁻¹
  calc
    _ = ∑ z, u * ∑ f, verificationBadWeight P.seedProbability (fun _ : Records n => z)
        (P.guess z) P.verification (P.actualAcceptanceWeight z) f xy := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [P.actualBadWeight_eq]
      dsimp [jointSeedProbability, u]
      split_ifs <;> simp
    _ ≤ ∑ _z : RawTargets n, u * (2 : ℝ) ^ (-(r : ℤ)) := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (by dsimp [u]; positivity)
      exact sum_verificationBadWeight_le P.seedProbability P.seed_nonneg
        (fun _ : Records n => z) (P.guess z) P.verification
        (P.actualAcceptanceWeight z) (P.actualAcceptanceWeight_le_one z)
        ((2 : ℝ) ^ (-(r : ℤ))) (by positivity)
        (by
          intro z z' hzz
          convert! P.twoUniversal z z' hzz using 1
          apply Finset.sum_congr rfl
          intro f _
          by_cases hc : P.verification f z = P.verification f z' <;> simp [hc]) xy
    _ = (2 : ℝ) ^ (-(r : ℤ)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [rawTargets_card n P.divisible]
      simp only [Nat.cast_pow, Nat.cast_ofNat, u]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Exact partition of actual accepted transitions into correct and incorrect
reconciliation, with no additional protocol comparison or postselection. -/
theorem acceptedKernel_weight_partition
    (i : RawTargets n × P.PublicTranscript) (xy : Records n) :
    P.acceptedKernel.weight i xy = P.goodKernel.weight i xy + P.badKernel.weight i xy := by
  simp only [acceptedKernel, goodKernel, badKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [P.goodAccepted_iff a.1 a.2 xy]
  by_cases ha : P.accepted a.1 a.2 xy <;>
    by_cases hg : P.guess a.1 xy = some a.1 <;>
    by_cases ho : P.output a.1 a.2 xy = i <;> simp [ha, hg, ho]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- Incorrect-reconciliation accepted mass for the actual full-transcript
output, with arbitrary separable Eve and no normalization by acceptance. -/
theorem actual_incorrectAccepted_mass_le
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hwm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    (∑ i, realTrace (P.badKernel.mapDensity w (recordMeasure n) i)) ≤
      (2 : ℝ) ^ (-(r : ℤ)) := by
  have hm : AEStronglyMeasurable (fun xy => ∑ i, P.badKernel.weight i xy) (recordMeasure n) :=
    (Finset.measurable_sum _ (fun i _ => P.badKernel.measurable i)).aestronglyMeasurable
  have hb : ∀ᵐ xy ∂recordMeasure n, ‖∑ i, P.badKernel.weight i xy‖ ≤ (1 : ℝ) := by
    apply Eventually.of_forall
    intro xy
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => P.badKernel.nonneg i xy))]
    exact P.badKernel.total_le_one xy
  have hi := (traceCLM.integrable_comp hwi).bdd_smul 1 hm hb
  change Integrable (fun xy => (∑ i, P.badKernel.weight i xy) * realTrace (w xy))
    (recordMeasure n) at hi
  rw [FiniteClassicalKernel.mapDensity_trace_eq _ hwi hwp]
  calc
    _ ≤ ∫ xy, (2 : ℝ) ^ (-(r : ℤ)) * realTrace (w xy) ∂recordMeasure n := by
      apply integral_mono_ae hi
        ((traceCLM.integrable_comp hwi).const_mul ((2 : ℝ) ^ (-(r : ℤ))))
      filter_upwards [hwp] with xy hxy
      exact mul_le_mul_of_nonneg_right (P.badKernel_total_le xy) hxy.trace_nonneg
    _ = (2 : ℝ) ^ (-(r : ℤ)) * ∫ xy, realTrace (w xy) ∂recordMeasure n := integral_const_mul _ _
    _ ≤ (2 : ℝ) ^ (-(r : ℤ)) :=
      (mul_le_mul_of_nonneg_left hwm (by positivity)).trans_eq (mul_one _)

/-- The partition holds for the actual arbitrary-Eve operator output family. -/
theorem acceptedKernel_map_partition
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (i : RawTargets n × P.PublicTranscript) :
    P.acceptedKernel.mapDensity w (recordMeasure n) i =
      P.goodKernel.mapDensity w (recordMeasure n) i + P.badKernel.mapDensity w (recordMeasure n) i := by
  change densityIntegral (selectedDensity (P.acceptedKernel.weight i) w) (recordMeasure n) = _
  calc
    _ = densityIntegral (fun xy => selectedDensity (P.goodKernel.weight i) w xy +
        selectedDensity (P.badKernel.weight i) w xy) (recordMeasure n) := by
      apply densityIntegral_congr_ae
      apply Eventually.of_forall
      intro xy
      simp only [selectedDensity, P.acceptedKernel_weight_partition, add_smul]
    _ = _ := densityIntegral_add (P.goodKernel.integrable_weighted hwi i)
      (P.badKernel.integrable_weighted hwi i)
      (selectedDensity_positive (Eventually.of_forall (P.goodKernel.nonneg i)) hwp)
      (selectedDensity_positive (Eventually.of_forall (P.badKernel.nonneg i)) hwp)

/-- The removed incorrect branch is positive, and its unhalved trace-norm
mass is at most the actual verification error. No purified-distance conversion. -/
theorem accepted_good_distance_le
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hwm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    (∀ i, Positive (P.acceptedKernel.mapDensity w (recordMeasure n) i -
      P.goodKernel.mapDensity w (recordMeasure n) i)) ∧
    (∑ i, ‖P.acceptedKernel.mapDensity w (recordMeasure n) i -
      P.goodKernel.mapDensity w (recordMeasure n) i‖) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  have he (i : RawTargets n × P.PublicTranscript) :
      P.acceptedKernel.mapDensity w (recordMeasure n) i -
        P.goodKernel.mapDensity w (recordMeasure n) i = P.badKernel.mapDensity w (recordMeasure n) i := by
    rw [P.acceptedKernel_map_partition hwi hwp i, add_sub_cancel_left]
  constructor
  · intro i
    rw [he]
    exact P.badKernel.mapDensity_positive hwi hwp i
  · simp_rw [he]
    have hn (i : RawTargets n × P.PublicTranscript) :
        ‖P.badKernel.mapDensity w (recordMeasure n) i‖ =
          realTrace (P.badKernel.mapDensity w (recordMeasure n) i) :=
      (P.badKernel.mapDensity_positive hwi hwp i).traceNorm_eq
    simp_rw [hn]
    exact P.actual_incorrectAccepted_mass_le hwi hwp hwm

end ReconciliationProtocol
end CVQKD.Parallel.Reconciliation
