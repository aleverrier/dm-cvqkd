import CVQKD.Fock.Occupation
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Data.Finsupp.Encodable

/-! Actual norm-topology separability of the countable occupation Fock space. -/
noncomputable section
open TopologicalSpace
namespace CVQKD.Fock

theorem separableSpace_of_countable_hilbertBasis {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) :
    SeparableSpace H := by
  apply isSeparable_univ_iff.mp
  have hs := ((Set.countable_range b).isSeparable.span (R := ℂ)).closure
  simpa only [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] using hs

instance separableSpace {M : Type*} [Countable M] : SeparableSpace (Space M) :=
  separableSpace_of_countable_hilbertBasis
    (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (Space M)))

end CVQKD.Fock
