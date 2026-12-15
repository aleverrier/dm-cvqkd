import CVQKD.Parallel.SourceReplacement.Vector
import CVQKD.Components.OpticalRegrouping
import CVQKD.Purification.FullCopyTensor
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! Full occupation regrouping and the action of an arbitrary bounded block map
on the transmitted subsystem. No finite occupation projection is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Components CVQKD.TraceClass

def abModeEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ ABModes n where
  toFun := Sum.elim (fun r => (r,0)) (fun r => (r,1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv p := by cases p <;> simp
  right_inv p := by rcases p with ⟨r,i⟩; fin_cases i <;> simp

/-- Alice is species 0 and the transmitted/Bob system is species 1. -/
def abOccupationPair (n : ℕ) :
    Occupation (Fin n) × Occupation (Fin n) ≃ Occupation (ABModes n) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.equivCongrLeft (abModeEquiv n))

def packAB (n : ℕ) (α β : Outcome n) : Amplitudes (ABModes n) :=
  renameAmplitude (abModeEquiv n) (sumAmplitude α β)

theorem opticalCoeff_packAB (n : ℕ) (α β : Outcome n) (a b : Occupation (Fin n)) :
    opticalCoeff (packAB n α β) (abOccupationPair n (a,b)) =
      opticalCoeff α a * opticalCoeff β b := by
  change opticalCoeff (renameAmplitude (abModeEquiv n) (sumAmplitude α β))
    (Finsupp.equivMapDomain (abModeEquiv n) (a.sumElim b)) = _
  rw [opticalCoeff_renameAmplitude, opticalCoeff_sumAmplitude]

theorem recordAmplitude_eq_pack (n : ℕ) (x y : Outcome n) :
    recordAmplitude n x y = packAB n x (conjugateRecord n y) := by
  ext ⟨r,i⟩
  fin_cases i <;> rfl

/-- Whole-block two-species optical space, with Alice grouped first. -/
def abSplit (n : ℕ) : Space (ABModes n) ≃ₗᵢ[ℂ]
    EveSpace (Occupation (Fin n)) (Space (Fin n)) :=
  (occupationReindex (abOccupationPair n)).trans
    (eveBasis (occupationBasis (ι := Occupation (Fin n)))).repr.symm

@[simp] theorem abSplit_apply (n : ℕ) (ψ : Space (ABModes n))
    (a b : Occupation (Fin n)) : abSplit n ψ a b = ψ (abOccupationPair n (a,b)) := by
  have h := congrArg (fun w : lp (fun _ : Occupation (Fin n) × Occupation (Fin n) => ℂ) 2 => w (a,b))
    ((eveBasis (occupationBasis (ι := Occupation (Fin n)))).repr.apply_symm_apply
      (occupationReindex (abOccupationPair n) ψ))
  simp only [eveBasis_repr, occupationReindex_apply] at h
  change inner ℂ (occupationBasis (ι := Occupation (Fin n)) b) (abSplit n ψ a) = _ at h
  have he : inner ℂ (occupationBasis (ι := Occupation (Fin n)) b) (abSplit n ψ a) =
      abSplit n ψ a b := (occupationBasis (ι := Occupation (Fin n))).repr_apply_apply _ _ |>.symm
  exact he.symm.trans h

/-- The n-copy squeezed source in the original optical AB occupation space. -/
def opticalSource (n : ℕ) (p : Parameter) : Space (ABModes n) :=
  (abSplit n).symm (source n p)

@[simp] theorem abSplit_opticalSource (n : ℕ) (p : Parameter) :
    abSplit n (opticalSource n p) = source n p := (abSplit n).apply_symm_apply _

@[simp] theorem opticalSource_norm (n : ℕ) (p : Parameter) : ‖opticalSource n p‖ = 1 := by
  rw [opticalSource, (abSplit n).symm.norm_map, source_norm]

theorem opticalSource_coefficient (n : ℕ) (p : Parameter) (a b : Occupation (Fin n)) :
    opticalSource n p (abOccupationPair n (a,b)) =
      if a = b then sourceCoeff n p a else 0 := by
  rw [← abSplit_apply, abSplit_opticalSource]
  simp only [source_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, occupationKet_apply]
  by_cases h : a = b <;> simp [h, eq_comm]

theorem abSplit_ket (n : ℕ) (a b : Occupation (Fin n)) :
    abSplit n (occupationKet (abOccupationPair n (a,b))) =
      eveProduct (occupationKet a) (occupationKet b) := by
  ext c d
  simp only [abSplit_apply, occupationKet_apply, eveProduct_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have he : abOccupationPair n (c,d) = abOccupationPair n (a,b) ↔ c = a ∧ d = b := by
    rw [← Prod.mk.injEq]
    exact (abOccupationPair n).injective.eq_iff
  simp only [he]
  split_ifs <;> simp_all

/-- The source is precisely the convergent physical diagonal occupation series. -/
theorem hasSum_opticalSource (n : ℕ) (p : Parameter) :
    HasSum (fun d : Occupation (Fin n) => sourceCoeff n p d •
      occupationKet (abOccupationPair n (d,d))) (opticalSource n p) := by
  have h := (abSplit n).symm.toLinearIsometry.toContinuousLinearMap.hasSum (hasSum_source n p)
  convert h using 1
  funext d
  rw [map_smul, ← abSplit_ket]
  change _ = sourceCoeff n p d • (abSplit n).symm (abSplit n (occupationKet _))
  rw [(abSplit n).symm_apply_apply]
  rfl

section Eve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def splitIndex (n : ℕ) (κ : Type*) :
    Occupation (Fin n) × (Occupation (Fin n) × κ) ≃ Occupation (ABModes n) × κ where
  toFun p := (abOccupationPair n (p.1,p.2.1),p.2.2)
  invFun p := ((abOccupationPair n).symm p.1 |>.1, ((abOccupationPair n).symm p.1 |>.2,p.2))
  left_inv p := by simp
  right_inv p := by simp

/-- Full associativity/regrouping with arbitrary retained Hilbert-space Eve. -/
def abEveSplit (n : ℕ) : EveSpace (Occupation (ABModes n)) E ≃ₗᵢ[ℂ]
    EveSpace (Occupation (Fin n)) (EveSpace (Occupation (Fin n)) E) :=
  (eveBasis (chosenBasis E)).repr.trans
    ((occupationReindex (splitIndex n (basisIndex E))).trans
      (eveBasis (eveBasis (chosenBasis E))).repr.symm)

@[simp] theorem abEveSplit_apply (n : ℕ) (ψ : EveSpace (Occupation (ABModes n)) E)
    (a b : Occupation (Fin n)) :
    abEveSplit n ψ a b = ψ (abOccupationPair n (a,b)) := by
  apply (chosenBasis E).repr.injective
  ext k
  have h := congrArg (fun w : lp
      (fun _ : Occupation (Fin n) × (Occupation (Fin n) × basisIndex E) => ℂ) 2 => w (a,(b,k)))
    ((eveBasis (eveBasis (chosenBasis E))).repr.apply_symm_apply
      (occupationReindex (splitIndex n (basisIndex E)) ((eveBasis (chosenBasis E)).repr ψ)))
  simp only [eveBasis_repr, occupationReindex_apply, eveBasis_apply, lp.inner_single_left] at h
  change inner ℂ ((chosenBasis E) k) (abEveSplit n ψ a b) =
    (eveBasis (chosenBasis E)).repr ψ (abOccupationPair n (a,b),k) at h
  rw [eveBasis_repr] at h
  simpa only [HilbertBasis.repr_apply_apply] using h

theorem abEveSplit_optical_product (n : ℕ) (α β : Outcome n) (e : E) :
    abEveSplit n (eveProduct (opticalCoherent (packAB n α β)) e) =
      eveProduct (opticalCoherent α) (eveProduct (opticalCoherent β) e) := by
  ext a b
  simp only [abEveSplit_apply, eveProduct_apply, opticalCoherent_apply,
    opticalCoeff_packAB, lp.coeFn_smul, Pi.smul_apply, smul_smul]

/-- The sequential Alice/Bob optical bra is the original recorded joint bra. -/
theorem sequential_bra (n : ℕ) (α β : Outcome n)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    eveBra (opticalCoherent β) (eveBra (opticalCoherent α) (abEveSplit n ψ)) =
      eveBra (opticalCoherent (packAB n α β)) ψ := by
  apply ext_inner_left ℂ
  intro e
  simp only [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  rw [← abEveSplit_optical_product]
  exact (abEveSplit (E := E) n).inner_map_map _ _

end Eve

section BlockMap
variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- I on Alice tensor an arbitrary bounded linear block map on the other system. -/
def onTransmitted (n : ℕ) (A : G →L[ℂ] H) :
    EveSpace (Occupation (Fin n)) G →L[ℂ] EveSpace (Occupation (Fin n)) H :=
  lp.mapCLM 2 (fun _ => A) (norm_nonneg A) (fun _ => le_rfl)

omit [CompleteSpace G] [CompleteSpace H] in
@[simp] theorem onTransmitted_apply (n : ℕ) (A : G →L[ℂ] H)
    (ψ : EveSpace (Occupation (Fin n)) G) (d : Occupation (Fin n)) :
    onTransmitted n A ψ d = A (ψ d) := rfl

omit [CompleteSpace G] [CompleteSpace H] in
@[simp] theorem onTransmitted_single (n : ℕ) (A : G →L[ℂ] H)
    (d : Occupation (Fin n)) (v : G) :
    onTransmitted n A (lp.single 2 d v) = lp.single 2 d (A v) := by
  ext b
  simp only [onTransmitted_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

theorem aliceBra_single (n : ℕ) (x : Space (Fin n)) (d : Occupation (Fin n)) (v : G) :
    eveBra x (lp.single 2 d v) = conj (x d) • v := by
  convert eveBra_single (M := Fin n) (E := G) x d v using 1
  congr 1
  ext i
  by_cases hi : i = d <;> simp [lp.single_apply, hi]

/-- Alice's literal partial bra commutes with every bounded linear map on the
entire transmitted block, including maps coupling all transmitted signals. -/
theorem aliceBra_commutes_blockMap (n : ℕ) (A : G →L[ℂ] H) (x : Space (Fin n)) :
    (eveBra x).comp (onTransmitted n A) = A.comp (eveBra x) := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro d
  ext v
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    onTransmitted_single]
  calc
    _ = conj (x d) • A v := aliceBra_single n x d (A v)
    _ = A (conj (x d) • v) := (A.map_smul _ _).symm
    _ = _ := congrArg A (aliceBra_single n x d v).symm

omit [CompleteSpace G] [CompleteSpace H] in
/-- The same tensor extension preserves norm when the full block map is isometric. -/
theorem onTransmitted_norm (n : ℕ) (A : G →ₗᵢ[ℂ] H)
    (ψ : EveSpace (Occupation (Fin n)) G) :
    ‖onTransmitted n A.toContinuousLinearMap ψ‖ = ‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h₁ := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (onTransmitted n A.toContinuousLinearMap ψ)
  have h₂ := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, onTransmitted_apply,
    LinearIsometry.coe_toContinuousLinearMap, A.norm_map] at h₁ h₂
  exact h₁.trans h₂.symm

end BlockMap
end CVQKD.Parallel.SourceReplacement
