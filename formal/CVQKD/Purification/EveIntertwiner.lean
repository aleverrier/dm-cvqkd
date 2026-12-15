import CVQKD.Purification.EveAction
import CVQKD.Purification.EveCutoff
import CVQKD.TraceClass.FiniteTensor
import CVQKD.TraceClass.LocalAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.TraceClass ContinuousLinearMap Matrix
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem eveCutoffInclude_product (K : ℕ) (x : EuclideanSpace ℂ (CutoffIndex M K)) (e : E) :
    eveCutoffInclude K (finiteProduct x e) = eveProduct (cutoffInclude M K x) e := by
  apply lp.ext
  funext d
  rw [eveCutoffInclude_apply, eveProduct_apply, cutoffInclude_apply]
  split_ifs <;> simp

theorem eveCutoffInclude_insert (K : ℕ) (b : CutoffIndex M K) (e : E) :
    eveCutoffInclude K (TraceClass.insert b e) = eveProduct (occupationKet b.val) e := by
  rw [← finiteProduct_basis, eveCutoffInclude_product, cutoffInclude_basis]

omit [CompleteSpace E] in
theorem liftMatrix_product {I : Type*} [Fintype I] (A : Matrix I I ℂ)
    (x : EuclideanSpace ℂ I) (e : E) :
    liftMatrix A (finiteProduct x e) = finiteProduct (A.toEuclideanLin x) e := by
  ext i
  simp [liftMatrix_apply, finiteProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]

theorem eveABAction_intertwines (n K : ℕ) (U : ModeUnitary n) :
    (eveABAction (E := E) n U).toLinearIsometry.toContinuousLinearMap ∘L
      (eveCutoffInclude K).toContinuousLinearMap =
    (eveCutoffInclude K).toContinuousLinearMap ∘L liftMatrix (abCutoffRepresentation n K U).val := by
  apply ContinuousLinearMap.ext
  intro x
  have hb (b : ABIndex n K) (e : E) :
      eveABAction n U (eveCutoffInclude K (TraceClass.insert b e)) =
        eveCutoffInclude K (liftMatrix (abCutoffRepresentation n K U).val (TraceClass.insert b e)) := by
    rw [eveCutoffInclude_insert, eveABAction_product, ← finiteProduct_basis,
      liftMatrix_product, eveCutoffInclude_product]
    congr 1
    symm
    change cutoffInclude (ABModes n) K
      ((cutoffUnitary (ABModes n) K (abUnitary n U)).val.toEuclideanLin
        (EuclideanSpace.basisFun (ABIndex n K) ℂ b)) = _
    have hm : (cutoffUnitary (ABModes n) K (abUnitary n U)).val.toEuclideanLin
        (EuclideanSpace.basisFun (ABIndex n K) ℂ b) =
        cutoffActionLinear (ABModes n) K (abUnitary n U)
          (EuclideanSpace.basisFun (ABIndex n K) ℂ b) := by
      apply PiLp.ext
      intro a
      change ((cutoffUnitary (ABModes n) K (abUnitary n U)).val *ᵥ _) a = _
      exact congrFun (cutoffUnitary_mulVec (ABModes n) K (abUnitary n U) _) a 
    rw [hm, cutoffAction_intertwines, cutoffInclude_basis]
    rfl
  have hx := sum_insert_coord x
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun b _ => hb b (x b))

/-- Equality of the complete side-information operators, not only marginals. -/
theorem eveABAction_include (n K : ℕ) (U : ModeUnitary n)
    (rho : TC (Blocks (ABIndex n K) E)) :
    crossMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap
      (includeEve K rho) =
    includeEve K (localCross (abCutoffRepresentation n K U).val
      (abCutoffRepresentation n K U).val rho) := by
  rw [includeEve, crossMap_comp, eveABAction_intertwines,
    localCross, crossMap_comp]

end CVQKD.Purification
