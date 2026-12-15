import CVQKD.Components.OneCopyCoordinates
import CVQKD.Purification.PureMarginals

/-! The actual finite-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
variable (n : ℕ)
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

def finiteCopyModeEquiv : Fin n ⊕ Fin n ≃ ABModes n where
  toFun := Sum.elim (fun r => (r,0)) (fun r => (r,1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv p := by cases p <;> simp
  right_inv p := by rcases p with ⟨r,i⟩; fin_cases i <;> simp

def finiteCopyOccupationPair : Occupation (Fin n) × Occupation (Fin n) ≃ Occupation (ABModes n) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.equivCongrLeft (finiteCopyModeEquiv n))

def packFiniteCopyAB (α β : Amplitudes (Fin n)) : Amplitudes (ABModes n) :=
  renameAmplitude (finiteCopyModeEquiv n) (sumAmplitude α β)

@[simp] theorem packFiniteCopyAB_zero (α β : Amplitudes (Fin n)) (r : Fin n) :
    packFiniteCopyAB n α β (r,0) = α r := rfl

@[simp] theorem packFiniteCopyAB_one (α β : Amplitudes (Fin n)) (r : Fin n) :
    packFiniteCopyAB n α β (r,1) = β r := rfl

theorem opticalCoeff_packFiniteCopyAB (α β : Amplitudes (Fin n))
    (a b : Occupation (Fin n)) :
    opticalCoeff (packFiniteCopyAB n α β) (finiteCopyOccupationPair n (a,b)) =
      opticalCoeff α a * opticalCoeff β b := by
  change opticalCoeff (renameAmplitude (finiteCopyModeEquiv n) (sumAmplitude α β))
    (Finsupp.equivMapDomain (finiteCopyModeEquiv n) (a.sumElim b)) = _
  rw [opticalCoeff_renameAmplitude, opticalCoeff_sumAmplitude]

def conjugateFiniteCopyOutcome (y : Outcome n) : Amplitudes (Fin n) :=
  WithLp.toLp 2 (fun r => conj (y r))

@[simp] theorem conjugateFiniteCopyOutcome_apply (y : Outcome n) (r : Fin n) :
    conjugateFiniteCopyOutcome n y r = conj (y r) := rfl

theorem recordAmplitude_eq_pack (x y : Outcome n) :
    recordAmplitude n x y = packFiniteCopyAB n x (conjugateFiniteCopyOutcome n y) := by
  apply PiLp.ext
  rintro ⟨r,i⟩
  fin_cases i <;> rfl

private def bobSplitIndex :
    Occupation (Fin n) × (Occupation (Fin n) × Occupation (ABModes n)) ≃
      Occupation (ABModes n) × Occupation (ABModes n) where
  toFun p := (finiteCopyOccupationPair n (p.2.1,p.1),p.2.2)
  invFun p := (((finiteCopyOccupationPair n).symm p.1).2, (((finiteCopyOccupationPair n).symm p.1).1,p.2))
  left_inv p := by simp
  right_inv p := by simp

def finiteCopyBobSplit :
    EveSpace (Occupation (ABModes n)) (CanonicalCopy n) ≃ₗᵢ[ℂ]
      EveSpace (Occupation (Fin n)) (EveSpace (Occupation (Fin n)) (CanonicalCopy n)) :=
  (eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr.trans
    ((occupationReindex (bobSplitIndex n)).trans
      (eveBasis (eveBasis (occupationBasis (ι := Occupation (ABModes n))))).repr.symm)

@[simp] theorem finiteCopyBobSplit_apply
    (ψ : EveSpace (Occupation (ABModes n)) (CanonicalCopy n))
    (a b : Occupation (Fin n)) (e : Occupation (ABModes n)) :
    finiteCopyBobSplit n ψ b a e = ψ (finiteCopyOccupationPair n (a,b)) e := by
  have h := congrArg (fun w : lp
      (fun _ : Occupation (Fin n) × (Occupation (Fin n) × Occupation (ABModes n)) => ℂ) 2 =>
        w (b,(a,e)))
    ((eveBasis (eveBasis (occupationBasis (ι := Occupation (ABModes n))))).repr.apply_symm_apply
      (occupationReindex (bobSplitIndex n)
        ((eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr ψ)))
  simp only [eveBasis_repr, occupationReindex_apply] at h
  change _ = (eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr ψ
    (finiteCopyOccupationPair n (a,b),e) at h
  rw [eveBasis_repr] at h
  simp only [eveBasis_apply, lp.inner_single_left] at h
  change inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e) (finiteCopyBobSplit n ψ b a) =
    inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e)
      (ψ (finiteCopyOccupationPair n (a,b))) at h
  have he (v : CanonicalCopy n) : inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e) v = v e :=
    (occupationBasis (ι := Occupation (ABModes n))).repr_apply_apply _ _ |>.symm
  simpa only [he] using h

theorem finiteCopyBobSplit_optical_product (α β : Amplitudes (Fin n)) (e : CanonicalCopy n) :
    finiteCopyBobSplit n (eveProduct (opticalCoherent (packFiniteCopyAB n α β)) e) =
      eveProduct (opticalCoherent β) (eveProduct (opticalCoherent α) e) := by
  apply lp.ext
  funext b
  apply lp.ext
  funext a
  apply lp.ext
  funext d
  simp only [finiteCopyBobSplit_apply, eveProduct_apply, opticalCoherent_apply,
    opticalCoeff_packFiniteCopyAB n, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem finiteCopy_sequential_bra (α β : Amplitudes (Fin n))
    (ψ : EveSpace (Occupation (ABModes n)) (CanonicalCopy n)) :
    eveBra (opticalCoherent α) (eveBra (opticalCoherent β) (finiteCopyBobSplit n ψ)) =
      eveBra (opticalCoherent (packFiniteCopyAB n α β)) ψ := by
  apply ext_inner_left ℂ
  intro e
  simp only [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  rw [← finiteCopyBobSplit_optical_product n, (finiteCopyBobSplit n).inner_map_map]

/-- The actual unnormalized Alice/Eve vector after Bob alone, at physical
amplitude conjugate(y). The subsequent normalization is proved separately. -/
def finiteCopyBobVector (Λ : ParameterMatrix) (y : Outcome n) :
    EveSpace (Occupation (Fin n)) (CanonicalCopy n) :=
  eveBra (opticalCoherent (conjugateFiniteCopyOutcome n y)) (finiteCopyBobSplit n (componentVector n Λ))

theorem finiteCopyBobVector_aliceBra (Λ : ParameterMatrix) (x y : Outcome n) :
    eveBra (opticalCoherent x) (finiteCopyBobVector n Λ y) = retainedVector n Λ (x,y) := by
  rw [finiteCopyBobVector, finiteCopy_sequential_bra n, ← recordAmplitude_eq_pack n]
  rfl

end CVQKD.Components
