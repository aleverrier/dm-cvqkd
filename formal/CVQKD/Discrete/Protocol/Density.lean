import CVQKD.Discrete.Protocol.Attack
import CVQKD.Energy.OpticalDensity

/-! Literal counting on discrete words and volume on Bob's complex record. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels
  CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.TraceClass.HermitianTC CVQKD.Energy TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (C : Constellation m) (N : BlockChannel n E)

def prepareMeasure (r : Words n m) (y : Outcome n) : HermitianTC E :=
  (Real.pi ^ n)⁻¹ • (wordProb C r • preparedDensity n N (sent C r) y)

theorem prepareMeasure_positive (r : Words n m) (y : Outcome n) :
    Positive (prepareMeasure C N r y) :=
  ((sandwichMap_positive _ (N.hermitian_positive (rankOneHermitian_positive _))).smul
    (wordProb_nonneg C r)).smul (by positivity)

theorem prepareMeasure_exact (K : Mixing m) (r : Words n m) (y : Outcome n) :
    toTC (prepareMeasure C N r y) = (Real.pi ^ n)⁻¹ •
      sampleState (samplingMap C K) (attacked C K N) r y := by
  rw [sample_state_preparation, prepareMeasure, map_smul, map_smul]
  rfl

set_option synthInstance.maxHeartbeats 150000 in
theorem accepted_exact {l : ℕ} (T : ScoreTest n m l) (K : Mixing m)
    (r : Words n m) (y : Outcome n) :
    toTC ((T.accepted r).indicator (prepareMeasure C N r) y) = (Real.pi ^ n)⁻¹ •
      (T.accepted r).indicator (sampleState (samplingMap C K) (attacked C K N) r) y := by
  by_cases hy : y ∈ T.accepted r
  · simpa only [Set.indicator_of_mem hy] using prepareMeasure_exact C N K r y
  · simp [Set.indicator_of_notMem hy]

variable [SeparableSpace E]

theorem integrable_prepareMeasure (r : Words n m) : Integrable (prepareMeasure C N r) := by
  let e := conjugationIsometry n
  let ρ := N.hermitian (rankOneHermitian (opticalCoherent (sent C r)))
  have hi := (e.measurePreserving.integrable_comp_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr (integrable_opticalDensity_volume ρ)
  exact (hi.smul (wordProb C r)).smul ((Real.pi ^ n)⁻¹)

theorem word_mass (r : Words n m) :
    (∫ y, realTrace (prepareMeasure C N r y)) = wordProb C r := by
  let e := conjugationIsometry n
  let ρ := N.hermitian (rankOneHermitian (opticalCoherent (sent C r)))
  have ht := integral_opticalDensity_trace (show Positive ρ from
    N.hermitian_positive (rankOneHermitian_positive _))
  rw [opticalMeasure, Fintype.card_fin, integral_smul_measure, ENNReal.toReal_ofReal
    (by positivity), smul_eq_mul] at ht
  have he := e.measurePreserving.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z => realTrace (opticalDensity ρ z))
  change (∫ y, realTrace ((Real.pi ^ n)⁻¹ • (wordProb C r • opticalDensity ρ (e y)))) = _
  simp only [map_smul, smul_eq_mul, integral_const_mul]
  rw [he, mul_left_comm, ht]
  simp [ρ, opticalCoherent_norm]

theorem prepareMeasure_normalized :
    (∑ r, ∫ y, realTrace (prepareMeasure C N r y)) = 1 := by
  simp_rw [word_mass]
  exact wordProb_total C n

theorem accepted_mass_le_one {l : ℕ} (T : ScoreTest n m l) :
    (∑ r, ∫ y, realTrace ((T.accepted r).indicator (prepareMeasure C N r) y)) ≤ 1 := by
  refine le_trans ?_ (prepareMeasure_normalized C N).le
  apply Finset.sum_le_sum
  intro r _
  refine integral_mono (traceCLM.integrable_comp
    ((integrable_prepareMeasure C N r).indicator (T.measurable_accepted r)))
    (traceCLM.integrable_comp (integrable_prepareMeasure C N r)) ?_
  intro y
  change realTrace ((T.accepted r).indicator (prepareMeasure C N r) y) ≤
    realTrace (prepareMeasure C N r y)
  by_cases hy : y ∈ T.accepted r
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, map_zero]
    exact (prepareMeasure_positive C N r y).trace_nonneg

end CVQKD.Discrete
