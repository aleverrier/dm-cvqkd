import CVQKD.Discrete.Protocol.Raw
import CVQKD.Security.PublicKeys
import CVQKD.Security.ClassicalRefinement
import CVQKD.Parallel.Extraction.Composition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete


variable {Z F Key H : Type*} [Fintype Z] [Fintype F] [Fintype Key]
  [DecidableEq Key] [Nonempty Key] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Distances to subnormalized raw-key blocks dominated by a common
trace-class operator of trace at most a. This depends on the state before
privacy amplification and does not depend on the extractor or key length. -/
def smoothingCosts (ω : Z → HermitianTC H) (a : ℝ) : Set ℝ :=
  {d | ∃ (W : Z → HermitianTC H) (S : HermitianTC H),
    (∀ z, Positive (W z)) ∧ (∑ z, realTrace (W z)) ≤ 1 ∧ Positive S ∧ realTrace S ≤ a ∧
    (∀ z, Positive (S - W z)) ∧ d = blockNorm (fun z => ω z - W z)}

def smoothingCost (ω : Z → HermitianTC H) (a : ℝ) : ℝ := sInf (smoothingCosts ω a)

theorem smoothing_nonempty (ω : Z → HermitianTC H) {a : ℝ} (ha : 0 ≤ a) :
    (smoothingCosts ω a).Nonempty := by
  refine ⟨blockNorm ω,fun _ => 0,0,fun _ => positive_zero,by simp,positive_zero,?_,?_,?_⟩
  · simpa only [map_zero] using ha
  · intro z
    rw [sub_zero]
    exact positive_zero
  · simp

theorem smoothing_nonneg (ω : Z → HermitianTC H) (a : ℝ) : 0 ≤ smoothingCost ω a := by
  by_cases h : (smoothingCosts ω a).Nonempty
  · apply le_csInf h
    rintro d ⟨W,S,_,_,_,_,_,rfl⟩
    exact blockNorm_nonneg _
  · rw [smoothingCost, Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

theorem smoothing_witness (ω W : Z → HermitianTC H) (S : HermitianTC H) {a : ℝ}
    (hw : ∀ z, Positive (W z)) (ht : (∑ z, realTrace (W z)) ≤ 1)
    (hs : Positive S) (ha : realTrace S ≤ a) (hd : ∀ z, Positive (S - W z)) :
    smoothingCost ω a ≤ blockNorm (fun z => ω z - W z) := by
  apply csInf_le _ (show _ ∈ smoothingCosts ω a from ⟨W,S,hw,ht,hs,ha,hd,rfl⟩)
  refine ⟨0,?_⟩
  rintro d ⟨W',S',_,_,_,_,_,rfl⟩
  exact blockNorm_nonneg _

theorem smoothed_extraction (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → Key) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC H) {a : ℝ} (ha : 0 ≤ a) :
    secrecyDefect p h ω ≤ smoothingCost ω a +
      (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a) := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (smoothing_nonempty ω ha)
  rintro d ⟨W,S,hw,ht,hs,hs',hd,rfl⟩
  have he := operator_leftover_hashing p hp h hh W S hw hs hd
  have hl := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) (Fintype.card Key))
  have hm := (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _)
    hs.trace_nonneg) ht).trans hl
  have hx := he.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num))
  linarith [secrecyDefect_approximation p hp h ω W]

end CVQKD.Discrete
