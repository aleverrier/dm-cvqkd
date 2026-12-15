import CVQKD.Components.FiniteCopyCoordinates
import CVQKD.Fock.CoherentTensor

/-! The literal physical coherent vector and actual honest/Eve component
have finite products of their one-copy occupation coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder TensorProduct
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

def firstPhysicalOccupation (n m : ℕ) (d : Occupation (PhysicalModes (n + m))) :
    Occupation (PhysicalModes n) :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (splitModes n m) d)).1

def secondPhysicalOccupation (n m : ℕ) (d : Occupation (PhysicalModes (n + m))) :
    Occupation (PhysicalModes m) :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (splitModes n m) d)).2

theorem firstPhysicalOccupation_inl (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin n) (j : Fin 2) :
    firstPhysicalOccupation n m d (Sum.inl (i,j)) = d (Sum.inl (Fin.castAdd m i,j)) := by
  simp only [firstPhysicalOccupation, Finsupp.fst_sumFinsuppEquivProdFinsupp,
    Finsupp.equivMapDomain_apply]
  rw [← splitModes_left_first n m i j, Equiv.symm_apply_apply]

theorem firstPhysicalOccupation_inr (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin n) (j : Fin 2) :
    firstPhysicalOccupation n m d (Sum.inr (i,j)) = d (Sum.inr (Fin.castAdd m i,j)) := by
  simp only [firstPhysicalOccupation, Finsupp.fst_sumFinsuppEquivProdFinsupp,
    Finsupp.equivMapDomain_apply]
  rw [← splitModes_right_first n m i j, Equiv.symm_apply_apply]

theorem secondPhysicalOccupation_inl (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin m) (j : Fin 2) :
    secondPhysicalOccupation n m d (Sum.inl (i,j)) = d (Sum.inl (Fin.natAdd n i,j)) := by
  simp only [secondPhysicalOccupation, Finsupp.snd_sumFinsuppEquivProdFinsupp,
    Finsupp.equivMapDomain_apply]
  rw [← splitModes_left_second n m i j, Equiv.symm_apply_apply]

theorem secondPhysicalOccupation_inr (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin m) (j : Fin 2) :
    secondPhysicalOccupation n m d (Sum.inr (i,j)) = d (Sum.inr (Fin.natAdd n i,j)) := by
  simp only [secondPhysicalOccupation, Finsupp.snd_sumFinsuppEquivProdFinsupp,
    Finsupp.equivMapDomain_apply]
  rw [← splitModes_right_second n m i j, Equiv.symm_apply_apply]

theorem normalizedCoherent_coeff_split (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (d : Occupation (PhysicalModes (n + m))) :
    normalizedCoherent (n + m) Λ d =
      normalizedCoherent n Λ (firstPhysicalOccupation n m d) *
        normalizedCoherent m Λ (secondPhysicalOccupation n m d) := by
  have h := congrArg (fun v : Space (PhysicalModes n ⊕ PhysicalModes m) =>
      v (Finsupp.equivMapDomain (splitModes n m) d))
    (normalizedCoherent_copy_split n m hn hm Λ hΛ)
  change normalizedCoherent (n + m) Λ
      ((Finsupp.equivCongrLeft (splitModes n m)).symm
        ((Finsupp.equivCongrLeft (splitModes n m)) d)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem physicalOccupationCopies_first (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin n) :
    physicalOccupationCopies n (firstPhysicalOccupation n m d) i =
      physicalOccupationCopies (n + m) d (Fin.castAdd m i) := by
  ext a
  rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;>
    simp only [physicalOccupationCopies_apply, embedPhysicalCopyMode, Sum.map_inl, Sum.map_inr,
      firstPhysicalOccupation_inl, firstPhysicalOccupation_inr]

theorem physicalOccupationCopies_second (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin m) :
    physicalOccupationCopies m (secondPhysicalOccupation n m d) i =
      physicalOccupationCopies (n + m) d (Fin.natAdd n i) := by
  ext a
  rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;>
    simp only [physicalOccupationCopies_apply, embedPhysicalCopyMode, Sum.map_inl, Sum.map_inr,
      secondPhysicalOccupation_inl, secondPhysicalOccupation_inr]

@[simp] theorem physicalOccupationCopies_one (d : Occupation (PhysicalModes 1)) (i : Fin 1) :
    physicalOccupationCopies 1 d i = d := by
  ext a
  rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;>
    have hr : r = i := Subsingleton.elim _ _ <;> subst r <;> rfl

theorem normalizedCoherent_coeff_finiteProduct (r : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (d : Occupation (PhysicalModes (r + 1))) :
    normalizedCoherent (r + 1) Λ d =
      ∏ i : Fin (r + 1), normalizedCoherent 1 Λ (physicalOccupationCopies (r + 1) d i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rw [normalizedCoherent_coeff_split (r + 1) 1 (by omega) (by omega) Λ hΛ,
      ih]
    simp only [physicalOccupationCopies_first]
    have hs := physicalOccupationCopies_second (r + 1) 1 d 0
    rw [physicalOccupationCopies_one] at hs
    rw [hs]
    rfl

theorem componentVector_coeff_finiteProduct (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (d e : Occupation (ABModes n)) :
    componentVector n Λ d e = ∏ i : Fin n,
      componentVector 1 Λ (copyOccupationCopies n d i) (copyOccupationCopies n e i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [componentVector, physicalEveEquiv_apply]
  rw [normalizedCoherent_coeff_finiteProduct r Λ hΛ]
  simp only [physicalOccupationCopies_paired]

end CVQKD.Components
