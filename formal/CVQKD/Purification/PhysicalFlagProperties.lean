import CVQKD.Purification.PhysicalFlag
import CVQKD.Purification.PhysicalMarginal

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.TraceClass ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem compressEve_positive (K : ℕ) (rho : TC (EveSpace (Occupation M) E))
    (hr : rho.val.IsPositive) : (compressEve K rho).val.IsPositive :=
  hr.conj_adjoint (eveCutoffCoordinates (M := M) (E := E) K)

theorem includeEve_positive (K : ℕ) (rho : TC (Blocks (CutoffIndex M K) E))
    (hr : rho.val.IsPositive) : (includeEve K rho).val.IsPositive :=
  hr.conj_adjoint (eveCutoffInclude (M := M) (E := E) K).toContinuousLinearMap

theorem includeEve_support (K : ℕ) (rho : TC (Blocks (CutoffIndex M K) E)) :
    sandwich (evePhotonCutoff K) (includeEve K rho).val = (includeEve K rho).val := by
  have h : evePhotonCutoff K ∘L (eveCutoffInclude (M := M) (E := E) K).toContinuousLinearMap =
      (eveCutoffInclude K).toContinuousLinearMap := by
    rw [evePhotonCutoff, eveCutoffCoordinates, comp_assoc,
      (eveCutoffInclude (M := M) (E := E) K).adjoint_comp_self, one_def, comp_id]
  have ht : crossMap (evePhotonCutoff K) (evePhotonCutoff K) (includeEve K rho) = includeEve K rho := by
    rw [includeEve, crossMap_comp, h]
  exact congrArg Subtype.val ht

theorem physicalFlagged_positive (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (hr : rho.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    (physicalFlagged n K rho).val.IsPositive := by
  rw [physicalFlagged_eq_include n K rho hs]
  exact includeEve_positive K _ (finiteFlagged_positive n K _ (compressEve_positive K rho hr))

theorem physicalFlagged_trace (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) : trace (physicalFlagged n K rho) = trace rho := by
  rw [physicalFlagged_eq_include n K rho hs, includeEve_trace, finiteFlagged_trace,
    compressEve_trace K rho hs]

theorem physicalFlagged_support (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    sandwich (evePhotonCutoff K) (physicalFlagged n K rho).val = (physicalFlagged n K rho).val := by
  rw [physicalFlagged_eq_include n K rho hs]
  exact includeEve_support K _

theorem physicalFlagged_marginal (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    supportedMarginal K (physicalFlagged n K rho) =
      includeMatrix K (physicalTwirl n K (marginal (compressEve K rho))) := by
  rw [supportedMarginal, physicalFlagged_eq_include n K rho hs,
    compressEve_include, finiteFlagged_marginal]

theorem physicalFlagged_classical (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val)
    (d f : Occupation (ABModes n)) : FlagDiagonal (occupationBlock (physicalFlagged n K rho) d f) := by
  rw [physicalFlagged_eq_include n K rho hs, occupationBlock_include]
  split_ifs
  · exact finiteFlagged_classical n K _ _ _
  all_goals exact flagDiagonalSubmodule.zero_mem

theorem fullTag_product_rankOne {ι J : Type*} [Fintype J] (j : J)
    (x y : lp (fun _ : ι => ℂ) 2) (e f : E) :
    fullTag j (rankOneTC (eveProduct x e) (eveProduct y f)) =
      rankOneTC (eveProduct x (TraceClass.insert j e)) (eveProduct y (TraceClass.insert j f)) := by
  rw [fullTag, crossMap_rankOne]
  have h (z : lp (fun _ : ι => ℂ) 2) (g : E) :
      (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap (eveProduct z g) =
        eveProduct z (TraceClass.insert j g) := by
    apply lp.ext
    funext i
    change TraceClass.insert j (z i • g) = z i • TraceClass.insert j g
    exact map_smul (TraceClass.insert j) _ _
  rw [h, h]

end CVQKD.Purification
