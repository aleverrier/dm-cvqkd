import CVQKD.Purification.EveTensor
import CVQKD.TraceClass.Separable
import Mathlib.Topology.Algebra.Module.Basic

/-! A countable completed occupation tensor with a separable Hilbert Eve
is separable. The proof uses dense finite-support vectors, not a dimension
or rank bound on Eve. -/
noncomputable section
open scoped BigOperators Classical
open TopologicalSpace Filter
namespace CVQKD.Purification
variable {ι E : Type*} [Countable ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [SeparableSpace E]

instance eveSpace_separable : SeparableSpace (EveSpace ι E) := by
  let s : Set (EveSpace ι E) := ⋃ i : ι,
    Set.range (lp.single (E := fun _ : ι => E) 2 i)
  have hs : IsSeparable s := .iUnion fun i =>
    isSeparable_range (lp.isometry_single (E := fun _ : ι => E) (p := 2) i).continuous
  have hd : Dense (Submodule.span ℂ s : Set (EveSpace ι E)) := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single (show (2 : ENNReal) ≠ ⊤ by norm_num) x)
    apply Eventually.of_forall
    intro t
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
      (Set.mem_iUnion.mpr ⟨i, ⟨x i, rfl⟩⟩)
  apply isSeparable_univ_iff.mp
  rw [← hd.closure_eq]
  exact hs.span.closure

end CVQKD.Purification
