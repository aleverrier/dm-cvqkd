import CVQKD.Parallel.Reconciliation.Protocol
import CVQKD.Parallel.Reconciliation.PrehashSeeded

/-! A single actual trace-nonincreasing classical transition from full XYE
records to private Z and the entire pre-hashing public transcript. The raw
uniform target is private randomness; only F_ver is an independent public seed.
The same kernel is applied to the real density and its full witness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory TopologicalSpace CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace ReconciliationProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : ReconciliationProtocol n m r q F)

/-- Fresh independent uniform target, followed by the independent verification seed. -/
def jointSeedProbability (a : RawTargets n × F) : ℝ :=
  ((2 : ℝ) ^ (2*n))⁻¹ * P.seedProbability a.2

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem jointSeedProbability_nonneg (a : RawTargets n × F) :
    0 ≤ P.jointSeedProbability a :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _)) (P.seed_nonneg a.2)

set_option linter.unusedSectionVars false in
theorem jointSeedProbability_sum : ∑ a, P.jointSeedProbability a = 1 := by
  simp only [jointSeedProbability, Fintype.sum_prod_type, ← Finset.mul_sum, P.seed_sum, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [rawTargets_card n P.divisible]
  push_cast
  exact inv_mul_cancel₀ (show (2 : ℝ) ^ (2*n) ≠ 0 by positivity)

set_option linter.unusedSectionVars false in
theorem measurable_output (z : RawTargets n) (f : F) : Measurable (P.output z f) := by
  exact measurable_const.prodMk
    (((measurable_announce n P.divisible q z).comp measurable_snd).prodMk
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_const)))))

/-- Actual accepted output, including possible incorrect reconciliation. -/
def acceptedKernel : FiniteClassicalKernel (Outcome n × Outcome n)
    (RawTargets n × P.PublicTranscript) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.output a.1 a.2)
    (fun a => P.measurable_output a.1 a.2)
    (fun a => {p | P.accepted a.1 a.2 p}) (fun a => P.measurableSet_accepted a.1 a.2)

/-- The proof's good restriction uses exactly the same actual announcement,
message and acceptance functions; there is no witness-specific decoder. -/
def goodKernel : FiniteClassicalKernel (Outcome n × Outcome n)
    (RawTargets n × P.PublicTranscript) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.output a.1 a.2)
    (fun a => P.measurable_output a.1 a.2)
    (fun a => {p | P.goodAccepted a.1 p}) (fun a => P.measurableSet_goodAccepted a.1)

/-- Incorrect accepted reconciliation, a proof restriction of the actual output. -/
def badKernel : FiniteClassicalKernel (Outcome n × Outcome n)
    (RawTargets n × P.PublicTranscript) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.output a.1 a.2)
    (fun a => P.measurable_output a.1 a.2)
    (fun a => {p | P.accepted a.1 a.2 p ∧ P.guess a.1 p ≠ some a.1})
    (fun a => (P.measurableSet_accepted a.1 a.2).inter
      (((measurableSet_singleton (some a.1)).preimage (P.measurable_guess a.1)).compl))

set_option linter.unusedSectionVars false in
/-- A full output fixes both sampled seeds; it never announces the raw target
as part of the public transcript. -/
theorem output_seed_eq {z : RawTargets n} {c : Announcement n q} {f : F}
    {s : Syndrome m} {t : VerificationTag r} {u v : Unit}
    (a : RawTargets n × F) (p : Outcome n × Outcome n)
    (h : P.output a.1 a.2 p = (z,c,f,s,t,u,v)) : a = (z,f) := by
  apply Prod.ext
  · exact congrArg (fun b : RawTargets n × P.PublicTranscript => b.1) h
  · exact congrArg (fun b : RawTargets n × P.PublicTranscript => b.2.2.1) h

/-- Literal good-output weights, ready for comparison with the continuous
soft-density extension and finite syndrome/tag leakage. -/
theorem goodKernel_weight (z : RawTargets n) (c : Announcement n q) (f : F)
    (s : Syndrome m) (t : VerificationTag r) (u v : Unit)
    (p : Outcome n × Outcome n) :
    P.goodKernel.weight (z,c,f,s,t,u,v) p =
      ((2 : ℝ) ^ (2*n))⁻¹ * P.seedProbability f *
        if P.goodAccepted z p ∧ announce n P.divisible q z p.2 = c ∧
          P.syndrome z = s ∧ P.verification f z = t then 1 else 0 := by
  classical
  cases u
  cases v
  simp only [goodKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (z,f)]
  · simp only [output, Prod.mk.injEq, true_and, and_true, jointSeedProbability]
    split_ifs <;> simp_all
  · intro a _ hne
    apply if_neg
    intro h
    exact hne (P.output_seed_eq a p h.2)
  · simp

theorem badKernel_weight (z : RawTargets n) (c : Announcement n q) (f : F)
    (s : Syndrome m) (t : VerificationTag r) (u v : Unit)
    (p : Outcome n × Outcome n) :
    P.badKernel.weight (z,c,f,s,t,u,v) p =
      ((2 : ℝ) ^ (2*n))⁻¹ * P.seedProbability f *
        if P.accepted z f p ∧ P.guess z p ≠ some z ∧
          announce n P.divisible q z p.2 = c ∧
          P.syndrome z = s ∧ P.verification f z = t then 1 else 0 := by
  classical
  cases u
  cases v
  simp only [badKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (z,f)]
  · simp only [output, Prod.mk.injEq, true_and, and_true, jointSeedProbability]
    split_ifs <;> simp_all [and_assoc]
  · intro a _ hne
    apply if_neg
    intro h
    exact hne (P.output_seed_eq a p h.2)
  · simp

/-- The actual good-output transition vanishes outside the invariant virtual event. -/
theorem goodKernel_weight_zero_outside_virtual
    (i : RawTargets n × P.PublicTranscript) (p : Outcome n × Outcome n)
    (hp : p ∉ virtualGramEvent n P.rectangle.region) : P.goodKernel.weight i p = 0 := by
  classical
  simp only [goodKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  apply Finset.sum_eq_zero
  intro a _
  apply if_neg
  intro h
  exact hp (P.goodAccepted_implies_virtual a.1 p h.1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- Early virtual acceptance changes none of the actual good outputs. -/
theorem goodKernel_virtual_indicator_eq (w : (Outcome n × Outcome n) → HermitianTC E) :
    P.goodKernel.mapDensity ((virtualGramEvent n P.rectangle.region).indicator w)
      (volume.prod volume) = P.goodKernel.mapDensity w (volume.prod volume) :=
  P.goodKernel.mapDensity_indicator_eq _ P.goodKernel_weight_zero_outside_virtual w

/-- Same full classical map, same unhalved approximation error, arbitrary Eve.
No marginal equality or correlation assumption between real and witness is used. -/
theorem goodKernel_error_le
    (real witness : (Outcome n × Outcome n) → HermitianTC E)
    (hr : Integrable real (volume.prod volume))
    (hw : Integrable witness (volume.prod volume))
    (hrp : ∀ᵐ p ∂volume.prod volume, Positive (real p))
    (hwp : ∀ᵐ p ∂volume.prod volume, Positive (witness p))
    (δ : ℝ) (hδ : (∫ p, ‖real p - witness p‖ ∂volume.prod volume) ≤ δ) :
    (∑ i, ‖P.goodKernel.mapDensity real (volume.prod volume) i -
      P.goodKernel.mapDensity witness (volume.prod volume) i‖) ≤ δ :=
  (P.goodKernel.mapDensity_distance_le hr hw hrp hwp).trans hδ

end ReconciliationProtocol
end CVQKD.Parallel.Reconciliation
