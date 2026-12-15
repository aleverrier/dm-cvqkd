import CVQKD.TraceClass.TraceNormMap
import CVQKD.TraceClass.MatrixInterface
import CVQKD.Finite.Defect

/-! Exact agreement between the new Hermitian trace norm and the established
unhalved matrix trace norm. The upper bound uses the existing finite spectral
positive/negative decomposition; the lower bound tests every positive
decomposition of the actual operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I : Type*} [Fintype I] [DecidableEq I]

def matrixOf : HermitianTC (EuclideanSpace ℂ I) →ₗ[ℝ] Matrix I I ℂ :=
  (matrixEquiv.symm.toLinearMap.restrictScalars ℝ).comp toTC

@[simp] theorem matrixEquiv_matrixOf (T : HermitianTC (EuclideanSpace ℂ I)) :
    matrixEquiv (matrixOf T) = toTC T := matrixEquiv.apply_symm_apply _

theorem matrixOf_hermitian (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixOf T).IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm (operator T).toLinearMap)).IsSymmetric
  rw [LinearEquiv.apply_symm_apply]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp (operator_adjoint T)

theorem matrixOf_positive {T : HermitianTC (EuclideanSpace ℂ I)} (hT : Positive T) :
    (matrixOf T).PosSemidef := by
  rw [← matrixEquiv_positive, matrixEquiv_matrixOf]
  exact hT

theorem matrixOf_trace (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixOf T).trace.re = realTrace T := by
  change (matrixOf T).trace.re = (trace (toTC T)).re
  rw [← matrixEquiv_matrixOf T, matrixEquiv_trace]

set_option maxHeartbeats 800000 in
def ofMatrix : HermitianMat I ℂ →ₗ[ℝ] HermitianTC (EuclideanSpace ℂ I) where
  toFun M := ofSelfAdjoint (matrixEquiv M.mat)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr M.H).clm_adjoint_eq
  map_add' M N := by
    apply operator_injective
    exact congrArg (fun T : TC (EuclideanSpace ℂ I) => T.val) (matrixEquiv.map_add M.mat N.mat)
  map_smul' c M := by
    apply operator_injective
    exact congrArg (fun T : TC (EuclideanSpace ℂ I) => T.val)
      ((matrixEquiv.toLinearMap.restrictScalars ℝ).map_smul c M.mat)

@[simp] theorem ofMatrix_toTC (M : HermitianMat I ℂ) : toTC (ofMatrix M) = matrixEquiv M.mat := rfl

@[simp] theorem matrixOf_ofMatrix (M : HermitianMat I ℂ) : matrixOf (ofMatrix M) = M.mat :=
  matrixEquiv.symm_apply_apply _

@[simp] theorem ofMatrix_matrixOf (T : HermitianTC (EuclideanSpace ℂ I)) :
    ofMatrix ⟨matrixOf T, matrixOf_hermitian T⟩ = T := by
  apply operator_injective
  change (matrixEquiv (matrixOf T)).val = operator T
  rw [matrixEquiv_matrixOf]
  rfl

theorem ofMatrix_trace (M : HermitianMat I ℂ) : realTrace (ofMatrix M) = M.trace := by
  rw [← matrixOf_trace, matrixOf_ofMatrix, HermitianMat.trace_eq_re_trace]
  rfl

theorem ofMatrix_positive {M : HermitianMat I ℂ} (hM : 0 ≤ M) : Positive (ofMatrix M) := by
  change (matrixEquiv M.mat).val.IsPositive
  rw [matrixEquiv_positive]
  exact HermitianMat.zero_le_iff.mp hM

theorem matrixOf_traceNorm_positive {T : HermitianTC (EuclideanSpace ℂ I)} (hT : Positive T) :
    (matrixOf T).traceNorm = realTrace T := by
  have h := congrArg (RCLike.re (K := ℂ)) (matrixOf_positive hT).traceNorm_eq_trace
  simp only [RCLike.ofReal_re] at h
  change (matrixOf T).traceNorm = (matrixOf T).trace.re at h
  exact h.trans (matrixOf_trace T)

theorem matrix_traceNorm_le (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixOf T).traceNorm ≤ traceNorm T := by
  apply le_traceNorm
  intro A B hA hB hT
  rw [hT, map_sub, sub_eq_add_neg]
  exact (Matrix.traceNorm_add_le _ _).trans (by
    rw [Matrix.traceNorm_neg, matrixOf_traceNorm_positive hA, matrixOf_traceNorm_positive hB])

/-- Exact equality with the established finite trace norm, not equivalence
up to a dimension constant or a replacement by a Hilbert-Schmidt norm. -/
theorem ofMatrix_traceNorm (M : HermitianMat I ℂ) : traceNorm (ofMatrix M) = M.mat.traceNorm := by
  apply le_antisymm
  · rw [CVQKD.Finite.traceNorm_eq_trace_posPart_add_trace_negPart]
    have h := traceNorm_le_decomposition
      (ofMatrix_positive (HermitianMat.posPart_nonneg M))
      (ofMatrix_positive (HermitianMat.negPart_nonneg M))
      (by rw [← map_sub, HermitianMat.posPart_add_negPart] : ofMatrix M = ofMatrix M⁺ - ofMatrix M⁻)
    simpa only [ofMatrix_trace] using h
  · simpa only [matrixOf_ofMatrix] using matrix_traceNorm_le (ofMatrix M)

theorem matrixOf_traceNorm (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixOf T).traceNorm = ‖T‖ := by
  have h := ofMatrix_traceNorm (⟨matrixOf T, matrixOf_hermitian T⟩ : HermitianMat I ℂ)
  rw [ofMatrix_matrixOf] at h
  exact h.symm

def matrixHermitianEquiv : HermitianMat I ℂ ≃ₗ[ℝ] HermitianTC (EuclideanSpace ℂ I) where
  toFun := ofMatrix
  invFun T := ⟨matrixOf T, matrixOf_hermitian T⟩
  left_inv M := HermitianMat.ext (matrixOf_ofMatrix M)
  right_inv := ofMatrix_matrixOf
  map_add' := ofMatrix.map_add
  map_smul' := ofMatrix.map_smul

instance : FiniteDimensional ℝ (HermitianTC (EuclideanSpace ℂ I)) :=
  matrixHermitianEquiv.finiteDimensional

def ofMatrixCLM : HermitianMat I ℂ →L[ℝ] HermitianTC (EuclideanSpace ℂ I) :=
  ofMatrix.toContinuousLinearMap

def matrixHermitianCLM : HermitianTC (EuclideanSpace ℂ I) →L[ℝ] HermitianMat I ℂ :=
  matrixHermitianEquiv.symm.toLinearMap.toContinuousLinearMap

end CVQKD.TraceClass.HermitianTC
