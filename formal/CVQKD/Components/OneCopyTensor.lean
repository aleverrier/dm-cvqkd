import CVQKD.Components.OneCopyCoordinates
import CVQKD.Purification.PureMarginals

/-! The actual one-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

def oneCopyModeEquiv : Fin 1 ⊕ Fin 1 ≃ ABModes 1 where
  toFun := Sum.elim (fun r => (r,0)) (fun r => (r,1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv p := by cases p <;> simp
  right_inv p := by rcases p with ⟨r,i⟩; fin_cases i <;> simp

def oneCopyOccupationPair : Occupation (Fin 1) × Occupation (Fin 1) ≃ Occupation (ABModes 1) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.equivCongrLeft oneCopyModeEquiv)

def packOneCopyAB (α β : Amplitudes (Fin 1)) : Amplitudes (ABModes 1) :=
  renameAmplitude oneCopyModeEquiv (sumAmplitude α β)

@[simp] theorem packOneCopyAB_zero (α β : Amplitudes (Fin 1)) (r : Fin 1) :
    packOneCopyAB α β (r,0) = α r := rfl

@[simp] theorem packOneCopyAB_one (α β : Amplitudes (Fin 1)) (r : Fin 1) :
    packOneCopyAB α β (r,1) = β r := rfl

theorem opticalCoeff_packOneCopyAB (α β : Amplitudes (Fin 1))
    (a b : Occupation (Fin 1)) :
    opticalCoeff (packOneCopyAB α β) (oneCopyOccupationPair (a,b)) =
      opticalCoeff α a * opticalCoeff β b := by
  change opticalCoeff (renameAmplitude oneCopyModeEquiv (sumAmplitude α β))
    (Finsupp.equivMapDomain oneCopyModeEquiv (a.sumElim b)) = _
  rw [opticalCoeff_renameAmplitude, opticalCoeff_sumAmplitude]

def conjugateOneCopyOutcome (y : Outcome 1) : Amplitudes (Fin 1) :=
  WithLp.toLp 2 (fun r => conj (y r))

@[simp] theorem conjugateOneCopyOutcome_apply (y : Outcome 1) (r : Fin 1) :
    conjugateOneCopyOutcome y r = conj (y r) := rfl

theorem recordAmplitude_one_eq_pack (x y : Outcome 1) :
    recordAmplitude 1 x y = packOneCopyAB x (conjugateOneCopyOutcome y) := by
  apply PiLp.ext
  rintro ⟨r,i⟩
  fin_cases i <;> rfl

private def bobSplitIndex :
    Occupation (Fin 1) × (Occupation (Fin 1) × Occupation (ABModes 1)) ≃
      Occupation (ABModes 1) × Occupation (ABModes 1) where
  toFun p := (oneCopyOccupationPair (p.2.1,p.1),p.2.2)
  invFun p := ((oneCopyOccupationPair.symm p.1).2, ((oneCopyOccupationPair.symm p.1).1,p.2))
  left_inv p := by simp
  right_inv p := by simp

def oneCopyBobSplit :
    EveSpace (Occupation (ABModes 1)) (CanonicalCopy 1) ≃ₗᵢ[ℂ]
      EveSpace (Occupation (Fin 1)) (EveSpace (Occupation (Fin 1)) (CanonicalCopy 1)) :=
  (eveBasis (occupationBasis (ι := Occupation (ABModes 1)))).repr.trans
    ((occupationReindex bobSplitIndex).trans
      (eveBasis (eveBasis (occupationBasis (ι := Occupation (ABModes 1))))).repr.symm)

@[simp] theorem oneCopyBobSplit_apply
    (ψ : EveSpace (Occupation (ABModes 1)) (CanonicalCopy 1))
    (a b : Occupation (Fin 1)) (e : Occupation (ABModes 1)) :
    oneCopyBobSplit ψ b a e = ψ (oneCopyOccupationPair (a,b)) e := by
  have h := congrArg (fun w : lp
      (fun _ : Occupation (Fin 1) × (Occupation (Fin 1) × Occupation (ABModes 1)) => ℂ) 2 =>
        w (b,(a,e)))
    ((eveBasis (eveBasis (occupationBasis (ι := Occupation (ABModes 1))))).repr.apply_symm_apply
      (occupationReindex bobSplitIndex
        ((eveBasis (occupationBasis (ι := Occupation (ABModes 1)))).repr ψ)))
  simp only [eveBasis_repr, occupationReindex_apply] at h
  change _ = (eveBasis (occupationBasis (ι := Occupation (ABModes 1)))).repr ψ
    (oneCopyOccupationPair (a,b),e) at h
  rw [eveBasis_repr] at h
  simp only [eveBasis_apply, lp.inner_single_left] at h
  change inner ℂ (occupationBasis (ι := Occupation (ABModes 1)) e) (oneCopyBobSplit ψ b a) =
    inner ℂ (occupationBasis (ι := Occupation (ABModes 1)) e)
      (ψ (oneCopyOccupationPair (a,b))) at h
  have he (v : CanonicalCopy 1) : inner ℂ (occupationBasis (ι := Occupation (ABModes 1)) e) v = v e :=
    (occupationBasis (ι := Occupation (ABModes 1))).repr_apply_apply _ _ |>.symm
  simpa only [he] using h

theorem oneCopyBobSplit_optical_product (α β : Amplitudes (Fin 1)) (e : CanonicalCopy 1) :
    oneCopyBobSplit (eveProduct (opticalCoherent (packOneCopyAB α β)) e) =
      eveProduct (opticalCoherent β) (eveProduct (opticalCoherent α) e) := by
  apply lp.ext
  funext b
  apply lp.ext
  funext a
  apply lp.ext
  funext d
  simp only [oneCopyBobSplit_apply, eveProduct_apply, opticalCoherent_apply,
    opticalCoeff_packOneCopyAB, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem oneCopy_sequential_bra (α β : Amplitudes (Fin 1))
    (ψ : EveSpace (Occupation (ABModes 1)) (CanonicalCopy 1)) :
    eveBra (opticalCoherent α) (eveBra (opticalCoherent β) (oneCopyBobSplit ψ)) =
      eveBra (opticalCoherent (packOneCopyAB α β)) ψ := by
  apply ext_inner_left ℂ
  intro e
  simp only [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  rw [← oneCopyBobSplit_optical_product, oneCopyBobSplit.inner_map_map]

/-- The actual unnormalized Alice/Eve vector after Bob alone, at physical
amplitude conjugate(y). The subsequent normalization is proved separately. -/
def oneCopyBobVector (Λ : ParameterMatrix) (y : Outcome 1) :
    EveSpace (Occupation (Fin 1)) (CanonicalCopy 1) :=
  eveBra (opticalCoherent (conjugateOneCopyOutcome y)) (oneCopyBobSplit (componentVector 1 Λ))

theorem oneCopyBobVector_aliceBra (Λ : ParameterMatrix) (x y : Outcome 1) :
    eveBra (opticalCoherent x) (oneCopyBobVector Λ y) = retainedVector 1 Λ (x,y) := by
  rw [oneCopyBobVector, oneCopy_sequential_bra, ← recordAmplitude_one_eq_pack]
  rfl

end CVQKD.Components
