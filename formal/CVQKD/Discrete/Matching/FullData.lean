import CVQKD.Discrete.Protocol.Protocol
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

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)

/-- Physical field before all testing and reconciliation, with the Bob
volume factor in sampleMeasure. -/
def fullData (z : Sample n m) := (Real.pi^n) • prepareMeasure C N z.2 z.1

theorem fullData_positive (z : Sample n m) : Positive (fullData C N z) :=
  (prepareMeasure_positive C N _ _).smul (by positivity)

def scoreEvent {l : ℕ} (T : ScoreTest n m l) : Set (Sample n m) :=
  {z | z.1 ∈ T.accepted z.2}

theorem restrict_fullData {l : ℕ} (T : ScoreTest n m l) :
    (scoreEvent T).indicator (fullData C N) = dataField T C M N := by
  funext ⟨y,r⟩
  have he := congrArg (fun x : HermitianTC E => (Real.pi^n) • x)
    (dataField_actual T C M N r y)
  rw [smul_inv_smul₀ (by positivity)] at he
  rw [he]
  by_cases hz : y ∈ T.accepted r <;> simp [scoreEvent,hz,fullData]

variable [SeparableSpace E]

theorem integrable_fullData : Integrable (fullData C N) (sampleMeasure n m) := by
  have hi (r : Words n m) : Integrable (fun y => fullData C N (y,r)) :=
    (integrable_prepareMeasure C N r).smul (Real.pi^n)
  have hm : StronglyMeasurable (fullData C N) := by
    let f (r : Words n m) (y : Outcome n) := fullData C N (y,r)
    have hc (r : Words n m) : Continuous (f r) := by
      let ρ := N.hermitian (rankOneHermitian (opticalCoherent (sent C r)))
      have hv := (continuous_opticalDensity ρ).comp (conjugationIsometry n).continuous
      exact ((hv.const_smul (wordProb C r)).const_smul ((Real.pi^n)⁻¹)).const_smul (Real.pi^n)
    have he : fullData C N = fun z : Sample n m =>
        ∑ r, {z : Sample n m | z.2 = r}.indicator (fun z => f r z.1) z := by
      funext z
      simp [Set.indicator,f]
    rw [he]
    exact Finset.univ.stronglyMeasurable_fun_sum fun r _ =>
      ((hc r).stronglyMeasurable.comp_measurable measurable_fst).indicator
        (measurable_snd (measurableSet_singleton r))
  rw [sampleMeasure, integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top]
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  exact ⟨Filter.Eventually.of_forall hi,integrable_count_iff.mpr (hasSum_fintype _).summable⟩

theorem fullData_mass :
    (∫ z, realTrace (fullData C N z) ∂sampleMeasure n m) = 1 := by
  rw [sample_integral (fun z => realTrace (fullData C N z))
    (traceCLM.integrable_comp (integrable_fullData C N))]
  refine Eq.trans ?_ (prepareMeasure_normalized C N)
  apply Finset.sum_congr rfl
  intro r _
  apply integral_congr_ae
  filter_upwards with y
  rw [fullData,map_smul,smul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

end CVQKD.Discrete
