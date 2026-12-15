import CVQKD.Discrete.Radial.Transport
import CVQKD.Discrete.Radial.Identity
import CVQKD.Discrete.Radial.Commute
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

theorem duplicate_fixed (hn : 0 < n) (v : PhysicalSpace n)
    (hv : ∀ U, passiveAction n U v = v) (m a : ℕ) (U : ModeUnitary n) :
    passiveAction n U (duplicate n m a v) = duplicate n m a v := by
  let R : CanonicalCopy n →L[ℂ] CanonicalCopy n := referenceAction n U
  have he : ∀ x : Joint n (CanonicalCopy n), fiberMap _ R (copyUnit n m a x) =
      copyUnit n m a (fiberMap _ R x) := by
    intro x
    apply lp.ext
    funext d
    exact (unit_rotation _ _ (pairShift_rotation hn U) a m (x d)).symm
  have hw := physical_action n U v
  rw [hv U] at hw
  apply (physicalEveEquiv n).injective
  rw [physical_action,duplicate_map,he]
  unfold copyUnit
  rw [← fiber_action,← hw]

theorem canonical_duplicates (hn : 2 ≤ n) {K q : ℕ}
    {ρ : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hρ : ρ.PosSemidef) (m : Fin q) :
    let ψ := canonicalVector n K ρ
    (∀ a : Fin (K+1), duplicate n m a ψ ∈ pairCutoff n (K+q-1)) ∧
    (∑ a : Fin (K+1), ‖duplicate n m a ψ‖^2) ≤ ρ.trace.re ∧
    (∑ a : Fin (K+1), copyUnit n a m (physicalEveEquiv n (duplicate n m a ψ))) =
      physicalEveEquiv n ψ := by
  have ⟨hv,hw⟩ := canonicalVector_separate_supports n K ρ
  exact ⟨fun a => fixed_vector_mem_pairCutoff n hn _ _
    (duplicate_fixed (by omega) _ (canonicalVector_fixed n K hρ) _ _)
    (duplicate_support (by omega) _ hv hw a m (by omega)),
    (duplicate_mass (by omega) K m _).trans_eq (canonicalVector_norm_sq n K hρ),
    duplicate_recover (by omega) _ hw m⟩

end CVQKD.Discrete
