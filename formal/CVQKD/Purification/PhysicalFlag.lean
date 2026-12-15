import CVQKD.Purification.EveIntertwiner
import CVQKD.Purification.Flagged

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.TraceClass ContinuousLinearMap
variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def eveOutputLinear (A : E →ₗᵢ[ℂ] F) : EveSpace ι E →ₗ[ℂ] EveSpace ι F where
  toFun x := ⟨fun i => A (x i), by
    apply memℓp_gen
    have h : Summable (fun i => ‖x i‖ ^ 2) := by
      simpa using (lp.memℓp x).summable (by norm_num)
    simpa using h⟩
  map_add' x y := by apply lp.ext; funext i; exact map_add A _ _
  map_smul' c x := by apply lp.ext; funext i; exact map_smul A _ _

def eveOutputIsometry (A : E →ₗᵢ[ℂ] F) : EveSpace ι E →ₗᵢ[ℂ] EveSpace ι F :=
  (eveOutputLinear A).isometryOfInner (fun x y => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum x y]
    apply tsum_congr
    intro i
    exact A.inner_map_map _ _)

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem eveOutputIsometry_apply (A : E →ₗᵢ[ℂ] F) (x : EveSpace ι E) (i : ι) :
    eveOutputIsometry A x i = A (x i) := rfl

def flagInsertIsometry {J : Type*} [Fintype J] (j : J) : E →ₗᵢ[ℂ] Blocks J E :=
  (TraceClass.insert j).toLinearMap.isometryOfInner (fun e f => by
    classical
    simp [insert_apply])

def fullTag {J : Type*} [Fintype J] (j : J) : TC (EveSpace ι E) →ₗ[ℂ] TC (EveSpace ι (Blocks J E)) :=
  crossMap (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap
    (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap

omit [CompleteSpace E] [CompleteSpace F] in
theorem eveOutput_include {M : Type*} [Fintype M] [DecidableEq M] (K : ℕ) (A : E →ₗᵢ[ℂ] F) :
    (eveOutputIsometry A).toContinuousLinearMap ∘L
      (eveCutoffInclude (M := M) K).toContinuousLinearMap =
    (eveCutoffInclude (M := M) K).toContinuousLinearMap ∘L onOutput A.toContinuousLinearMap := by
  ext x d
  change A (eveCutoffInclude K x d) = eveCutoffInclude K (onOutput A.toContinuousLinearMap x) d
  rw [eveCutoffInclude_apply, eveCutoffInclude_apply]
  split_ifs <;> simp

theorem fullTag_include {M : Type*} [Fintype M] [DecidableEq M] (K : ℕ)
    {J : Type*} [Fintype J] (j : J) (rho : TC (Blocks (CutoffIndex M K) E)) :
    fullTag j (includeEve K rho) = includeEve K (tag j rho) := by
  simp only [fullTag, includeEve, tag, crossMap_comp, eveOutput_include]
  rfl

/-- The actual physical flagged state, using full W_U tensor I_E and definite
output flags, with the same ensemble fixed before the attack. -/
def physicalFlagged (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E)) :
    TC (EveSpace (Occupation (ABModes n)) (Blocks (Flag n K) E)) :=
  ∑ j : Flag n K, ((fixedEnsemble n K).weight j : ℂ) • fullTag j
    (crossMap (eveABAction n ((fixedEnsemble n K).unitary j)).toLinearIsometry.toContinuousLinearMap
      (eveABAction n ((fixedEnsemble n K).unitary j)).toLinearIsometry.toContinuousLinearMap rho)

/-- Exact whole-operator equality preserves every Eve/flag correlation. -/
theorem physicalFlagged_eq_include (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    physicalFlagged n K rho = includeEve K (finiteFlagged n K (compressEve K rho)) := by
  conv_lhs => rw [← includeEve_compress K rho hs]
  simp only [physicalFlagged, finiteFlagged]
  rw [map_sum (includeEve (M := ABModes n) (E := Blocks (Flag n K) E) K)]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul (includeEve (M := ABModes n) (E := Blocks (Flag n K) E) K)]
  congr 1
  rw [eveABAction_include, fullTag_include]
  rfl

end CVQKD.Purification
