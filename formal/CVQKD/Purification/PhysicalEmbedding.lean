import CVQKD.Purification.ABAction
import CVQKD.Purification.Vectorization
import CVQKD.Invariant.PhysicalInterfaces

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution

/-- Inverse of the existing physical regrouping: first AB, then its canonical
copy (A′,B′). This differs from the c/d bank decomposition. -/
def pairedOccupation (n : ℕ) (d e : Occupation (ABModes n)) : Occupation (PhysicalModes n) :=
  Finsupp.equivMapDomain (regroupABCopy n).symm (d.sumElim e)

theorem pairedOccupation_injective (n : ℕ) :
    Function.Injective (fun de : Occupation (ABModes n) × Occupation (ABModes n) =>
      pairedOccupation n de.1 de.2) := by
  intro de fg h
  apply (Finsupp.sumFinsuppEquivProdFinsupp.symm).injective
  exact (Finsupp.equivCongrLeft (regroupABCopy n).symm).injective h

theorem pairedOccupation_abDegree (n : ℕ) (d e : Occupation (ABModes n)) :
    abPhotonDegree (pairedOccupation n d e) = d.degree := by
  simp [abPhotonDegree, pairedOccupation, Finsupp.equivMapDomain_apply,
    regroupABCopy, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pairedOccupation_copyDegree (n : ℕ) (d e : Occupation (ABModes n)) :
    copyPhotonDegree (pairedOccupation n d e) = e.degree := by
  simp [copyPhotonDegree, pairedOccupation, Finsupp.equivMapDomain_apply,
    regroupABCopy, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
    add_comm]

def physicalPairKet (n K : ℕ) (ab : ABIndex n K × ABIndex n K) : PhysicalSpace n :=
  occupationKet (pairedOccupation n ab.1.val ab.2.val)

theorem physicalPairKet_inner (n K : ℕ) (ab cd : ABIndex n K × ABIndex n K) :
    inner ℂ (physicalPairKet n K ab) (physicalPairKet n K cd) = if ab = cd then 1 else 0 := by
  simp only [physicalPairKet, occupationKet_inner]
  congr 1
  apply propext
  constructor
  · intro h
    have hp : (ab.1.val, ab.2.val) = (cd.1.val, cd.2.val) := pairedOccupation_injective n h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  · rintro rfl
    rfl

def physicalEmbedLinear (n K : ℕ) :
    EuclideanSpace ℂ (ABIndex n K × ABIndex n K) →ₗ[ℂ] PhysicalSpace n where
  toFun x := ∑ ab, x ab • physicalPairKet n K ab
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem physicalEmbedLinear_inner (n K : ℕ)
    (x y : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    inner ℂ (physicalEmbedLinear n K x) (physicalEmbedLinear n K y) = inner ℂ x y := by
  simp only [physicalEmbedLinear, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, physicalPairKet_inner, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, PiLp.inner_apply, RCLike.inner_apply]

/-- Actual isometric embedding into the unchanged four-species occupation space. -/
def physicalEmbed (n K : ℕ) :
    EuclideanSpace ℂ (ABIndex n K × ABIndex n K) →ₗᵢ[ℂ] PhysicalSpace n :=
  (physicalEmbedLinear n K).isometryOfInner (physicalEmbedLinear_inner n K)

theorem physicalEmbed_eq_sum (n K : ℕ)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    physicalEmbed n K x = ∑ ab, x ab • physicalPairKet n K ab := rfl

theorem physicalPairKet_regroup (n K : ℕ) (a b : ABIndex n K) :
    modeRename (regroupABCopy n) (physicalPairKet n K (a,b)) =
      modeUnionTensorIsometry (occupationKet a.val ⊗ₜ[ℂ] occupationKet b.val) := by
  rw [physicalPairKet, modeRename_ket, modeUnionTensorIsometry_ket]
  congr 1
  exact (Finsupp.equivCongrLeft (regroupABCopy n)).apply_symm_apply _

theorem physicalPairKet_abSupport (n K : ℕ) (ab : ABIndex n K × ABIndex n K) :
    abPhotonCutoff n K (physicalPairKet n K ab) = physicalPairKet n K ab := by
  apply lp.ext
  funext d
  simp only [abPhotonCutoff, occupationProjection_apply, physicalPairKet, occupationKet_apply]
  by_cases hd : d = pairedOccupation n ab.1.val ab.2.val
  · subst d
    simp [pairedOccupation_abDegree, ab.1.property]
  · simp [hd]

theorem physicalPairKet_copySupport (n K : ℕ) (ab : ABIndex n K × ABIndex n K) :
    copyPhotonCutoff n K (physicalPairKet n K ab) = physicalPairKet n K ab := by
  apply lp.ext
  funext d
  simp only [copyPhotonCutoff, occupationProjection_apply, physicalPairKet, occupationKet_apply]
  by_cases hd : d = pairedOccupation n ab.1.val ab.2.val
  · subst d
    simp [pairedOccupation_copyDegree, ab.2.property]
  · simp [hd]

theorem physicalEmbed_separate_supports (n K : ℕ)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    abPhotonCutoff n K (physicalEmbed n K x) = physicalEmbed n K x ∧
    copyPhotonCutoff n K (physicalEmbed n K x) = physicalEmbed n K x := by
  constructor <;> simp only [physicalEmbed_eq_sum, map_sum, map_smul,
    physicalPairKet_abSupport, physicalPairKet_copySupport]

theorem physicalEmbed_total_support (n K : ℕ)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    physicalPhotonCutoff n (2 * K) (physicalEmbed n K x) = physicalEmbed n K x := by
  exact separate_cutoffs_imply_total n K _
    (physicalEmbed_separate_supports n K x).1 (physicalEmbed_separate_supports n K x).2

end CVQKD.Purification
