import CVQKD.VirtualSymmetry.ControlledTransport
import CVQKD.VirtualSymmetry.MeasuredRecovery
import CVQKD.VirtualSymmetry.MeasuredFlag

/-! Identification of generic controlled transport with the actual physical
canonical measurement and the original accepted attack density. All recovery
capabilities are theorems of the constructed physical recovery channel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock
  CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- All hypotheses demanded of the generic transport map follow from the
constructed actual recovery, on every fixed-copy input. -/
theorem physicalRecovery_transport_capabilities (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1) :
    (∀ T, Positive T → Positive (physicalRecoveryCLM n K ρ hρ hs e0 he0 T)) ∧
    (∀ T, Positive T → realTrace (physicalRecoveryCLM n K ρ hρ hs e0 he0 T) = realTrace T) ∧
    (∀ T, FlagDiagonal (toTC (physicalRecoveryCLM n K ρ hρ hs e0 he0 T))) :=
  ⟨fun _ h => physicalRecoveryCLM_positive n K ρ hρ hs e0 he0 h,
    fun T _ => physicalRecoveryCLM_trace n K ρ hρ hs e0 he0 T,
    physicalRecoveryCLM_classical n K ρ hρ hs e0 he0⟩

/-- The literal controlled image of the fixed-compressed full canonical
measurement is exactly the original accepted field, retaining both X and Y. -/
theorem controlledImage_canonicalDensity (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    controlledImage n (fixedEnsemble n K).unitary (physicalRecoveryCLM n K ρ hρ hs e0 he0)
      (fun z => photonCompressionCLM (ABModes n) K
        (acceptedDensity n A (physicalToEve n
          (rankOneHermitian (canonicalVector n K (inputMarginal n K ρ)))) z)) z =
      acceptedDensity n A (ofPositive ρ hρ) z := by
  have he : (fun z => physicalRecoveryCLM n K ρ hρ hs e0 he0
      (photonCompressionCLM (ABModes n) K
        (acceptedDensity n A (physicalToEve n
          (rankOneHermitian (canonicalVector n K (inputMarginal n K ρ)))) z))) =
      acceptedDensity n A
        (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs)) :=
    funext (acceptedDensity_physicalRecovery n K ρ hρ hs e0 he0 A)
  unfold controlledImage
  rw [he]
  exact discard_undoClassicalFlag_physicalFlagged n K ρ hρ hs A hA z

end CVQKD.VirtualSymmetry
