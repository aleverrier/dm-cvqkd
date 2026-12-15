import CVQKD.Heterodyne.Density
import CVQKD.Purification.PhysicalFlagProperties
import CVQKD.TraceClass.TraceNormBlocks
import CVQKD.VirtualSymmetry.FlagUndo

/-! The actual physical flagged attack has exactly the rotated-record
classical density field. All Eve operators and both honest records survive. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock
  CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Retained bra contraction commutes with an actual output isometry on the
entire completed occupation tensor, without any cutoff. -/
theorem eveBra_outputIsometry {M : Type*} (x : Space M) (V : E →ₗᵢ[ℂ] F) :
    eveBra x ∘L (eveOutputIsometry V).toContinuousLinearMap =
      V.toContinuousLinearMap ∘L eveBra x := by
  ext ψ : 1
  apply ext_inner_left ℂ
  intro f
  have hc : eveCoordinate f (eveOutputIsometry V ψ) =
      eveCoordinate (V.toContinuousLinearMap.adjoint f) ψ := by
    apply lp.ext
    funext d
    exact (adjoint_inner_left V.toContinuousLinearMap (ψ d) f).symm
  change inner ℂ f (eveBra x (eveOutputIsometry V ψ)) =
    inner ℂ f (V.toContinuousLinearMap (eveBra x ψ))
  rw [inner_eveBra, hc, ← inner_eveBra, adjoint_inner_left]

/-- Attaching a definite flag before actual optical measurement attaches the
same flag to the retained Eve density afterward. -/
theorem rawDensity_fullTag (n : ℕ) {J : Type*} [Fintype J] (j : J)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E))
    (z : Outcome n × Outcome n) :
    rawDensity n (sandwichMap
      (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap ρ) z =
      sandwichMap (TraceClass.insert j) (rawDensity n ρ z) := by
  simp only [rawDensity, map_smul, sandwichMap_comp, eveBra_outputIsometry]
  rfl

theorem acceptedDensity_fullTag (n : ℕ) {J : Type*} [Fintype J] (j : J)
    (A : Set (Outcome n × Outcome n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E))
    (z : Outcome n × Outcome n) :
    acceptedDensity n A (sandwichMap
      (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap ρ) z =
      sandwichMap (TraceClass.insert j) (acceptedDensity n A ρ z) := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, rawDensity_fullTag]
  · simp only [acceptedDensity, Set.indicator_of_notMem hz, map_zero]

/-- A literal Hermitian representative of the full physical ensemble. -/
theorem physicalFlagged_hermitian_sum (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) :
    ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs) =
      ∑ j : Flag n K, (fixedEnsemble n K).weight j •
        sandwichMap (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap
          (sandwichMap
            (eveABAction n ((fixedEnsemble n K).unitary j)).toLinearIsometry.toContinuousLinearMap
            (ofPositive ρ hρ)) := by
  apply operator_injective
  change (physicalFlagged n K ρ).val = _
  simp only [physicalFlagged, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    sandwichMap_operator]
  rfl

/-- The full measured physical flag is the exact diagonal assembly of the
original accepted field at inverse-rotated honest records. -/
theorem acceptedDensity_physicalFlagged (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    acceptedDensity n A
      (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs)) z =
      diagonalAssembly (fun j : Flag n K => (fixedEnsemble n K).weight j •
        acceptedDensity n A (ofPositive ρ hρ)
          ((recordAction n ((fixedEnsemble n K).unitary j)).symm z)) := by
  rw [physicalFlagged_hermitian_sum n K ρ hρ hs]
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz]
    change rawDensityCLM n z (∑ j : Flag n K, (fixedEnsemble n K).weight j • _) = _
    rw [map_sum]
    simp only [map_smul, rawDensityCLM_apply, rawDensity_fullTag, rawDensity_covariance,
      diagonalAssembly]
    apply Finset.sum_congr rfl
    intro j _
    rw [Set.indicator_of_mem ((hA j z).mp hz)]
  · simp only [acceptedDensity, Set.indicator_of_notMem hz, diagonalAssembly]
    symm
    apply Finset.sum_eq_zero
    intro j _
    simp only [Set.indicator_of_notMem (mt (hA j z).mpr hz), smul_zero, map_zero]

/-- The actual measured physical flag is classical at every honest record. -/
theorem acceptedDensity_physicalFlagged_classical (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    FlagDiagonal (toTC (acceptedDensity n A
      (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs)) z)) := by
  rw [acceptedDensity_physicalFlagged n K ρ hρ hs A hA]
  exact diagonalAssembly_flagDiagonal _

/-- The literal controlled record change on the measured physical flag
recovers the original accepted field with an independent ensemble flag. -/
theorem undoClassicalFlag_physicalFlagged (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    undoClassicalFlag n (fixedEnsemble n K).unitary
      (acceptedDensity n A
        (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs))) z =
      diagonalAssembly (fun j : Flag n K => (fixedEnsemble n K).weight j •
        acceptedDensity n A (ofPositive ρ hρ) z) := by
  change diagonalAssembly (fun j => diagonalBlock j (acceptedDensity n A
    (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs))
      (recordAction n ((fixedEnsemble n K).unitary j) z))) = _
  congr 1
  funext j
  rw [acceptedDensity_physicalFlagged n K ρ hρ hs A hA,
    diagonalBlock_diagonalAssembly, MeasurableEquiv.symm_apply_apply]

/-- Discarding the independent flag returns precisely the original accepted
ordinary heterodyne field, retaining both X and Y and the entire Eve state. -/
theorem discard_undoClassicalFlag_physicalFlagged (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    discardFlag (undoClassicalFlag n (fixedEnsemble n K).unitary
      (acceptedDensity n A
        (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs))) z) =
      acceptedDensity n A (ofPositive ρ hρ) z := by
  rw [undoClassicalFlag_physicalFlagged n K ρ hρ hs A hA, discardFlag_diagonalAssembly,
    ← Finset.sum_smul, (fixedEnsemble n K).weight_sum, one_smul]

end CVQKD.VirtualSymmetry
