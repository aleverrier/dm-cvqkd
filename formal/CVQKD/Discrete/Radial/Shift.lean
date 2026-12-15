import CVQKD.Discrete.Radial.Damping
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

def referenceAction (n : ℕ) (U : ModeUnitary n) :=
  secondQuantizationEquiv (copyRotation n U)

theorem commute_equiv (A : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H)
    (h : ∀ x, A (U x) = U (A x)) (x : H) :
    A (adjoint (U : H →L[ℂ] H) x) = adjoint (U : H →L[ℂ] H) (A x) := by
  rw [U.adjoint_eq_symm]
  change A (U.symm x) = U.symm (A x)
  apply U.injective
  rw [← h,U.apply_symm_apply,U.apply_symm_apply]

def pairShift (n : ℕ) := polarShift (dampedRaise n)

variable {n : ℕ} (hn : 0 < n)
include hn

theorem pairShift_isometry :
    (adjoint (pairShift n)) ∘L (pairShift n) = ContinuousLinearMap.id ℂ _ :=
  polarShift_isometry _ (dampedRaise_injective n hn)

theorem pairShift_rotation (U : ModeUnitary n) (x : Space (ABModes n)) :
    pairShift n (referenceAction n U x) = referenceAction n U (pairShift n x) := by
  let V : Space (ABModes n) →L[ℂ] Space (ABModes n) := referenceAction n U
  have hh : dampedRaise n ∘L V = V ∘L dampedRaise n :=
    dampedRaise_intertwines n V V (fun q => raisedGrade_rotation n q U)
  have he : dampedRaise n ∘L adjoint V = adjoint V ∘L dampedRaise n := by
    ext z : 1
    exact commute_equiv _ (referenceAction n U) (fun u => DFunLike.congr_fun hh u) z
  exact DFunLike.congr_fun (polarShift_intertwines _ (dampedRaise_injective n hn) V V hh he) x

theorem pairShift_projection (P : ℕ → Prop) :
    pairShift n ∘L photons (ABModes n) (fun q => P (q+2)) =
      photons (ABModes n) P ∘L pairShift n := by
  have he : dampedRaise n ∘L photons (ABModes n) (fun q => P (q+2)) =
      photons (ABModes n) P ∘L dampedRaise n := by
    apply dampedRaise_intertwines
    intro q x
    rw [raisedGrade_in,raisedGrade_out]
  exact polarShift_intertwines _ (dampedRaise_injective n hn) _ _ he
    (by rw [photon_adjoint, photon_adjoint]; exact he)

end CVQKD.Discrete
