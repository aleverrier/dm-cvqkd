import CVQKD.Discrete.Abort.Verification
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

def Code.ready (r : Words n m) (j : Message n t q) : Prop :=
  ∃ a, D.certify T r j a

/-- Bob stops before sending any announcement. -/
def Code.preReject (x : Sample n m) : ℝ := if x.1 ∈ D.bob then 0 else 1

/-- Bob sent the quantized announcement and syndrome but Alice was not ready. -/
def Code.decoderReject (j : Message n t q) (x : Sample n m) : ℝ :=
  ∑ z : RawTargets n, if D.send z x.1 = j then
    if x.1 ∈ D.bob ∧ ¬D.ready T x.2 j then ((2 : ℝ)^(2*n))⁻¹ else 0
  else 0

theorem Code.decoderReject_measurable (j : Message n t q) :
    Measurable (D.decoderReject T j) := by
  have hc : MeasurableSet {r | ¬D.ready T r j} := Set.toFinite _ |>.measurableSet
  apply Finset.measurable_fun_sum
  intro z _
  have hs : Measurable (D.send z) :=
    (measurable_announce _ _ _ _).prodMk measurable_const
  exact Measurable.ite ((measurableSet_singleton j).preimage (hs.comp measurable_fst))
    (Measurable.ite ((D.measurable.preimage measurable_fst).inter (hc.preimage measurable_snd))
      measurable_const measurable_const) measurable_const

theorem Code.unique_decision (x : Sample n m) (j : Message n t q) :
    (∑ a, if x.1 ∈ D.bob ∧ D.certify T x.2 j a then ((2 : ℝ)^(2*n))⁻¹ else 0) +
      (if x.1 ∈ D.bob ∧ ¬D.ready T x.2 j then ((2 : ℝ)^(2*n))⁻¹ else 0) =
      if x.1 ∈ D.bob then ((2 : ℝ)^(2*n))⁻¹ else 0 := by
  by_cases hb : x.1 ∈ D.bob
  · by_cases hr : D.ready T x.2 j
    · obtain ⟨a,ha⟩ := hr
      have hr : D.ready T x.2 j := ⟨a,ha⟩
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) _]
      · simp [hb,hr,ha]
      · intro b _ hba
        apply if_neg
        intro h
        exact hba (Option.some.inj (h.2.1.symm.trans ha.1))
    · have hnone : ∀ a, ¬D.certify T x.2 j a := fun a ha => hr ⟨a,ha⟩
      simp [hb,hr,hnone]
  · simp [hb]

theorem Code.decoder_partition (x : Sample n m) :
    (∑ i, (D.kernel T).weight i x) + (∑ j, D.decoderReject T j x) + D.preReject x = 1 := by
  conv_lhs =>
    lhs; lhs
    simp only [Code.kernel,Code.weight,Fintype.sum_prod_type,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [Finset.sum_comm]
  conv_lhs => lhs; rhs; unfold Code.decoderReject; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,← Finset.sum_add_distrib,
    D.unique_decision T]
  by_cases hb : x.1 ∈ D.bob
  · simp only [hb, if_true, Code.preReject, add_zero, Finset.sum_const,Finset.card_univ,
      rawTargets_card n D.blocks,nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  · simp [hb, Code.preReject]

end CVQKD.Discrete
