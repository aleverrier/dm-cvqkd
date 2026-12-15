import CVQKD.Discrete.Protocol.Verification

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

variable {X J Z V Tag : Type*} [MeasurableSpace X] [Fintype J] [Fintype Z]
  [Fintype V] [Fintype Tag] [DecidableEq Tag]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] {μ : Measure X} (R : FiniteClassicalKernel X ((Z × Z) × J))

/-- Both raw strings with the complete transcript stored in orthogonal blocks. -/
def rawPair (μ : Measure X) (f : X → HermitianTC E) : Z × Z → HermitianTC (Blocks J E) :=
  fun ab => diagonalAssembly (fun j => R.mapDensity f μ (ab,j))

theorem rawPair_positive {f : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (ab : Z × Z) : Positive (rawPair R μ f ab) :=
  diagonalAssembly_positive _ (fun j => R.mapDensity_positive hf hp (ab,j))

theorem raw_contraction {f g : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (hq : ∀ᵐ x ∂μ, Positive (g x)) :
    blockNorm (fun z => bobMarginal (rawPair R μ f) z - bobMarginal (rawPair R μ g) z) ≤
      ∫ x, ‖f x - g x‖ ∂μ := by
  refine le_trans ?_ (R.mapDensity_distance_le hf hg hp hq)
  unfold blockNorm bobMarginal
  simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun b _ => norm_sum_le _ _)).trans_eq ?_
  rw [Finset.sum_comm]
  simp only [rawPair, ← diagonalAssembly_sub, diagonalAssembly_norm,Fintype.sum_prod_type]

variable [DecidableEq Z]

theorem raw_mismatch {f : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (hm : (∫ x, realTrace (f x) ∂μ) ≤ 1)
    {d : ℝ} (hd : 0 ≤ d) (he : ∀ x, ∑ i, errorWeight i * R.weight i x ≤ d) :
    mismatchMass (rawPair R μ f) ≤ d := by
  have hw : mismatchMass (rawPair R μ f) =
      ∑ i, errorWeight i * realTrace (R.mapDensity f μ i) := by
    unfold mismatchMass
    rw [Finset.sum_comm]
    simp only [rawPair, diagonalAssembly_trace, Fintype.sum_prod_type, errorWeight]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : a = b <;> simp [h]
  rw [hw,R.weighted_mapDensity_trace errorWeight hf hp]
  refine le_trans ?_ (mul_le_of_le_one_right hd hm)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((traceCLM.integrable_comp hf).const_mul d) ?_
  · filter_upwards [hp] with x hx
    apply mul_nonneg _ hx.trace_nonneg
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by unfold errorWeight; split <;> norm_num) (R.nonneg _ _)
  · filter_upwards [hp] with x hx
    exact mul_le_mul_of_nonneg_right (he x) hx.trace_nonneg

end CVQKD.Discrete
