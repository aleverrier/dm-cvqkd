import CVQKD.Fock.FiniteOccupationProduct
import CVQKD.Purification.FullCopyTensor
import CVQKD.Components.FiniteCopyBobTensor
import CVQKD.Components.OneCopyTensor

/-! Complete copy-coordinate bijections, retaining honest and Eve registers.
No photon cutoff or tensor-category construction is involved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

def copyOccupationCopies (n : ℕ) : Occupation (ABModes n) ≃ (Fin n → Occupation (ABModes 1)) where
  toFun d i := Finsupp.equivFunOnFinite.symm (fun a => d (i,a.2))
  invFun k := Finsupp.equivFunOnFinite.symm (fun a => k a.1 (0,a.2))
  left_inv d := by ext a; simp
  right_inv k := by
    funext i
    ext ⟨r,j⟩
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    simp

@[simp] theorem copyOccupationCopies_apply (n : ℕ) (d : Occupation (ABModes n))
    (i : Fin n) (r : Fin 1) (j : Fin 2) : copyOccupationCopies n d i (r,j) = d (i,j) := rfl

def outcomeOccupationCopies (n : ℕ) : Occupation (Fin n) ≃ (Fin n → Occupation (Fin 1)) where
  toFun d i := Finsupp.equivFunOnFinite.symm (fun _ => d i)
  invFun k := Finsupp.equivFunOnFinite.symm (fun i => k i 0)
  left_inv d := by ext i; simp
  right_inv k := by
    funext i
    apply Finsupp.ext
    intro r
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    simp

@[simp] theorem outcomeOccupationCopies_apply (n : ℕ) (d : Occupation (Fin n))
    (i : Fin n) (r : Fin 1) : outcomeOccupationCopies n d i r = d i := rfl

def embedPhysicalCopyMode (n : ℕ) (i : Fin n) : PhysicalModes 1 → PhysicalModes n :=
  Sum.map (fun a => (i,a.2)) (fun a => (i,a.2))

def physicalOccupationCopies (n : ℕ) : Occupation (PhysicalModes n) ≃
    (Fin n → Occupation (PhysicalModes 1)) where
  toFun d i := Finsupp.equivFunOnFinite.symm (fun a => d (embedPhysicalCopyMode n i a))
  invFun k := Finsupp.equivFunOnFinite.symm (Sum.elim
    (fun a => k a.1 (Sum.inl (0,a.2))) (fun a => k a.1 (Sum.inr (0,a.2))))
  left_inv d := by ext a; cases a <;> simp [embedPhysicalCopyMode]
  right_inv k := by
    funext i
    ext a
    rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;>
      have hr : r = 0 := Subsingleton.elim _ _ <;> subst r <;>
      simp [embedPhysicalCopyMode]

@[simp] theorem physicalOccupationCopies_apply (n : ℕ) (d : Occupation (PhysicalModes n))
    (i : Fin n) (a : PhysicalModes 1) :
    physicalOccupationCopies n d i a = d (embedPhysicalCopyMode n i a) := rfl

theorem physicalOccupationCopies_paired (n : ℕ) (d e : Occupation (ABModes n)) (i : Fin n) :
    physicalOccupationCopies n (pairedOccupation n d e) i =
      pairedOccupation 1 (copyOccupationCopies n d i) (copyOccupationCopies n e i) := by
  ext a
  rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;> fin_cases j <;>
    simp [physicalOccupationCopies_apply, pairedOccupation, Finsupp.equivMapDomain_apply,
      CVQKD.Invariant.regroupABCopy, embedPhysicalCopyMode]

theorem copyOccupationCopies_pair (n : ℕ) (a b : Occupation (Fin n)) (i : Fin n) :
    copyOccupationCopies n (finiteCopyOccupationPair n (a,b)) i =
      oneCopyOccupationPair (outcomeOccupationCopies n a i, outcomeOccupationCopies n b i) := by
  ext ⟨r,j⟩
  fin_cases j <;>
    simp [copyOccupationCopies_apply, finiteCopyOccupationPair, oneCopyOccupationPair,
      Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply,
      finiteCopyModeEquiv, oneCopyModeEquiv]

def copyProduct (n : ℕ) (v : Fin n → CanonicalCopy 1) : CanonicalCopy n :=
  occupationReindex (copyOccupationCopies n) (finiteOccupationProduct n v)

@[simp] theorem copyProduct_apply (n : ℕ) (v : Fin n → CanonicalCopy 1)
    (d : Occupation (ABModes n)) : copyProduct n v d = ∏ i, v i (copyOccupationCopies n d i) := rfl

theorem copyProduct_inner (n : ℕ) (v w : Fin n → CanonicalCopy 1) :
    inner ℂ (copyProduct n v) (copyProduct n w) = ∏ i, inner ℂ (v i) (w i) := by
  rw [copyProduct, copyProduct, (occupationReindex (copyOccupationCopies n)).inner_map_map,
    finiteOccupationProduct_inner]

theorem copyProduct_norm_sq (n : ℕ) (v : Fin n → CanonicalCopy 1) :
    ‖copyProduct n v‖ ^ 2 = ∏ i, ‖v i‖ ^ 2 := by
  rw [copyProduct, LinearIsometryEquiv.norm_map, finiteOccupationProduct_norm_sq]

def recordCopy (n : ℕ) (y : Outcome n) (i : Fin n) : Outcome 1 := WithLp.toLp 2 (fun _ => y i)

@[simp] theorem recordCopy_apply (n : ℕ) (y : Outcome n) (i : Fin n) (r : Fin 1) :
    recordCopy n y i r = y i := rfl

end CVQKD.Components
