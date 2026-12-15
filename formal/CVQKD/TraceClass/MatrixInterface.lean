import CVQKD.TraceClass.Finite
import Mathlib.Analysis.Matrix.Order

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every finite matrix is an actual trace-class operator in its fixed
orthonormal basis. This is a bijection of the entire operator spaces. -/
def matrixEquiv : Matrix I I ℂ ≃ₗ[ℂ] TC (EuclideanSpace ℂ I) where
  toFun M := ofFinite M.toEuclideanLin.toContinuousLinearMap
  invFun T := Matrix.toEuclideanLin.symm T.val.toLinearMap
  left_inv M := by simp [ofFinite]
  right_inv T := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T.val.toLinearMap)) v = T.val v
    rw [LinearEquiv.apply_symm_apply]
    rfl
  map_add' M N := by
    apply Subtype.ext
    ext v i
    simp [ofFinite, map_add]
  map_smul' c M := by
    apply Subtype.ext
    ext v i
    simp [ofFinite, map_smul]

theorem matrixEquiv_trace (M : Matrix I I ℂ) : trace (matrixEquiv M) = M.trace := by
  rw [trace_eq_finite]
  change LinearMap.trace ℂ (EuclideanSpace ℂ I) M.toEuclideanLin = M.trace
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.trace_toLin_eq M _

theorem matrixEquiv_positive (M : Matrix I I ℂ) :
    (matrixEquiv M).val.IsPositive ↔ M.PosSemidef := by
  change M.toEuclideanLin.toContinuousLinearMap.IsPositive ↔ M.PosSemidef
  rw [LinearMap.isPositive_toContinuousLinearMap_iff, Matrix.isPositive_toEuclideanLin_iff]

end CVQKD.TraceClass
