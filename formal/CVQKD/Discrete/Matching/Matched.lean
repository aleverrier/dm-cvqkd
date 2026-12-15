import CVQKD.Discrete.Matching.ErrorBranch
import CVQKD.Discrete.Matching.FullData

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete


variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (R : FiniteClassicalKernel X ((Z × Z) × J))

def correctR : FiniteClassicalKernel X (Z × J) where
  weight i := R.weight ((i.1,i.1),i.2)
  measurable i := R.measurable _
  nonneg i := R.nonneg _
  total_le_one x := by
    refine le_trans ?_ (R.total_le_one x)
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro a _
    exact Finset.single_le_sum (f := fun b => ∑ j, R.weight ((a,b),j) x)
      (fun i _ => Finset.sum_nonneg fun j _ => R.nonneg _ x) (Finset.mem_univ a)

def correctRaw (μ : Measure X) (f : X → HermitianTC E) (z : Z) :=
  diagonalAssembly (fun j => (correctR R).mapDensity f μ (z,j))

omit [SeparableSpace E] in
theorem correctRaw_eq (μ : Measure X) (f : X → HermitianTC E) :
    bobMarginal (matching (rawPair R μ f)) = correctRaw R μ f := by
  funext z
  simp only [bobMarginal, matching,copyKey,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  rfl

omit [DecidableEq Z] in
theorem correct_contraction {f g : X → HermitianTC E} (hf : Integrable f μ)
    (hg : Integrable g μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) (hq : ∀ᵐ x ∂μ, Positive (g x)) :
    blockNorm (fun z => correctRaw R μ f z - correctRaw R μ g z) ≤
      ∫ x, ‖f x - g x‖ ∂μ := by
  refine le_trans ?_ ((correctR R).mapDensity_distance_le hf hg hp hq)
  simp only [correctRaw,blockNorm,← diagonalAssembly_sub,diagonalAssembly_norm,Fintype.sum_prod_type]
  exact le_rfl

/-- Only equal raw pairs have to pass the virtual test. Unequal pairs
have no optical support restriction. -/
theorem matching_extraction {f g : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (hm : (∫ x, realTrace (f x) ∂μ) ≤ 1)
    (S : Set X) (hS : ∀ z j x, x ∉ S → R.weight ((z,z),j) x = 0)
    (hi : Integrable (S.indicator f) μ) (hg : Integrable g μ) (hq : ∀ᵐ x ∂μ, Positive (g x))
    {d δ a : ℝ} (hd : (∫ x, ‖S.indicator f x - g x‖ ∂μ) ≤ d)
    (hδ : 0 ≤ δ) (he : ∀ x, ∑ i, errorWeight i * R.weight i x ≤ δ)
    (p : F → ℝ) (hw : ProbabilityWeights p) (h : F → Z → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks J E)) (ha : 0 ≤ a) :
    jointError p h (rawPair R μ f) abort ≤
      δ + d + smoothingCost (correctRaw R μ g) a +
        (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a) := by
  have heq : correctRaw R μ f = correctRaw R μ (S.indicator f) := by
    unfold correctRaw
    rw [(correctR R).mapDensity_indicator_eq S (fun i => hS i.1 i.2) f]
  have hi' : ∀ᵐ x ∂μ, Positive (S.indicator f x) := by
    filter_upwards [hp] with x hx
    by_cases h : x ∈ S
    · simpa only [Set.indicator_of_mem h] using hx
    · rw [Set.indicator_of_notMem h]
      exact positive_zero
  have hx := mismatch_once p hw h _ (rawPair_positive R hf hp)
  rw [correctRaw_eq,heq] at hx
  have hc := raw_mismatch R hf hp hm hδ he
  have hext := approximation_cost p hw h _ _ d ((correct_contraction R hi hg hi' hq).trans hd)
  have hs := smoothed_extraction p hw h hh (correctRaw R μ g) ha
  rw [jointError,withAbort_distance]
  exact hx.trans (by linarith)

end CVQKD.Discrete
