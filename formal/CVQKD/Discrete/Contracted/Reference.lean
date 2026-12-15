import CVQKD.Discrete.Synthesis.Endpoint
import CVQKD.Discrete.Assembly.Mixture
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

def completeReference (B : H →L[ℂ] H) (ρ : HermitianTC H) :=
  sandwichMap B ρ + (1 - ‖sandwichMap B ρ‖) • ρ

theorem completeReference_facts (B : H →L[ℂ] H) (hb : ‖B‖ ≤ 1) (ρ : HermitianTC H)
    (hp : Positive ρ) (ht : realTrace ρ = 1) :
    Positive (completeReference B ρ) ∧ realTrace (completeReference B ρ) = 1 ∧
      operator (sandwichMap B ρ) ≤ operator (completeReference B ρ) := by
  have hh := sandwichMap_positive B hp
  have he : ‖sandwichMap B ρ‖ = realTrace (sandwichMap B ρ) := hh.traceNorm_eq
  have h : 0 ≤ 1 - ‖sandwichMap B ρ‖ := by
    rw [he,sub_nonneg]
    exact (sandwichMap_trace_le B hp).trans (by rw [ht,mul_one]; exact pow_le_one₀ (norm_nonneg _) hb)
  refine ⟨hh.add (hp.smul h),?_,?_⟩
  · rw [completeReference,map_add,map_smul,he,ht,smul_eq_mul]
    ring
  · rw [operator_le_iff_positive_sub,completeReference,add_sub_cancel_left]
    exact hp.smul h

theorem completeReference_meas {B : X → H →L[ℂ] H} {ρ : X → HermitianTC H}
    (hb : AEStronglyMeasurable B μ) (hr : AEStronglyMeasurable ρ μ) :
    AEStronglyMeasurable (fun x => completeReference (B x) (ρ x)) μ := by
  have he : AEStronglyMeasurable (fun x => sandwichMap (B x) (ρ x)) μ :=
    continuous_sandwichMap_joint.comp_aestronglyMeasurable (hb.prodMk hr)
  exact he.add ((aestronglyMeasurable_const.sub he.norm).smul hr)

theorem sandwich_words (B : H →L[ℂ] H) (hb : ‖B‖ ≤ 1) {ρ : HermitianTC H}
    (hp : Positive ρ) (ht : realTrace ρ = 1) {c : ℝ} (hc : 0 ≤ c)
    (w : J → H) (h : (∑ j, rankOne ℂ (w j) (w j)) ≤ c • operator ρ) :
    (∑ j, rankOne ℂ (B (w j)) (B (w j))) ≤ c • operator (completeReference B ρ) := by
  have hh : Positive (c • ρ - ∑ j, rankOneHermitian (w j)) := by
    rw [← operator_le_iff_positive_sub,map_smul,map_sum]
    exact h
  have he := sandwichMap_positive B hh
  rw [map_sub,map_smul,map_sum,← operator_le_iff_positive_sub,map_smul,map_sum] at he
  simp only [sandwichMap_rankOneHermitian] at he
  exact he.trans (smul_le_smul_of_nonneg_left (completeReference_facts B hb ρ hp ht).2.2 hc)

end CVQKD.Discrete
