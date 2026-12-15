import CVQKD.Discrete.Abort.Decision
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}

variable (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

abbrev Refusal (n t : ℕ) (q : Quantization) (V Tag : Type*) :=
  Unit ⊕ (Message n t q ⊕ Public n t q V Tag)

def Code.refusalWeight : Refusal n t q V Tag → Sample n m → ℝ :=
  Sum.elim (fun _ => D.preReject)
    (Sum.elim (D.decoderReject T) (rejectedVerification (D.kernel T) w tag))

omit [Fintype V] [Fintype Tag] in
theorem Code.refusalWeight_measurable (a : Refusal n t q V Tag) :
    Measurable (D.refusalWeight T w tag a) := by
  rcases a with _ | j | j
  · exact Measurable.ite (D.measurable.preimage measurable_fst) measurable_const measurable_const
  · exact D.decoderReject_measurable T j
  · exact Finset.measurable_fun_sum _ fun _ _ => ((D.kernel T).measurable _).mul_const _

omit [Fintype Tag] in
include hw in
theorem Code.refusalWeight_nonneg (a : Refusal n t q V Tag) (x : Sample n m) :
    0 ≤ D.refusalWeight T w tag a x := by
  rcases a with _ | j | j
  · change 0 ≤ D.preReject x
    unfold Code.preReject
    split <;> norm_num
  · change 0 ≤ D.decoderReject T j x
    apply Finset.sum_nonneg
    intro z _
    split_ifs <;> positivity
  · change 0 ≤ rejectedVerification (D.kernel T) w tag j x
    apply Finset.sum_nonneg
    intro _ _
    exact mul_nonneg ((D.kernel T).nonneg _ _) (by unfold rejectTag; split <;> simp [hw.1])

theorem Code.partition (x : Sample n m) :
    (∑ i, (D.checked T w hw tag).weight i x) + (∑ a, D.refusalWeight T w tag a x) = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  conv_lhs => rhs; lhs; rw [Fintype.sum_unique]
  change (∑ i, (verified (D.kernel T) w hw tag).weight i x) +
    (D.preReject x + ((∑ j, D.decoderReject T j x) +
    (∑ i, rejectedVerification (D.kernel T) w tag i x))) = 1
  have h := verified_partition (D.kernel T) w hw tag x
  linarith only [h, D.decoder_partition T x]

def Code.abort : FiniteClassicalKernel (Sample n m) (Refusal n t q V Tag) where
  weight := D.refusalWeight T w tag
  measurable := D.refusalWeight_measurable T w tag
  nonneg := D.refusalWeight_nonneg T w hw tag
  total_le_one x := by
    have h := D.partition T w hw tag x
    exact le_of_add_le_of_nonneg_right h.le
      (Finset.sum_nonneg fun i _ => (D.checked T w hw tag).nonneg i x)

end CVQKD.Discrete
