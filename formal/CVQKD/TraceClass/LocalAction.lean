import CVQKD.TraceClass.PartialTrace

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Two finite-register matrices act on an arbitrary trace-class extension. -/
def localCross (A B : Matrix L I ℂ) : TC (Blocks I F) →ₗ[ℂ] TC (Blocks L F) :=
  crossMap (liftMatrix A) (liftMatrix B)

theorem block_localCross (A B : Matrix L I ℂ) (T : TC (Blocks I F)) (l m : L) :
    block (localCross A B T) l m =
      ∑ a, ∑ b, (A l a * conj (B m b)) • block T a b := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro f
  change (liftMatrix A (T.val ((liftMatrix B).adjoint (insert m f)))) l = _
  rw [liftMatrix_adjoint, liftMatrix_insert]
  simp only [map_sum, map_smul, liftMatrix_apply, Matrix.conjTranspose_apply,
    Submodule.coe_sum, Submodule.coe_smul, _root_.sum_apply, _root_.smul_apply,
    block_apply, blocks_sum_apply, PiLp.smul_apply, Finset.smul_sum, smul_smul, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

theorem marginal_localCross (A B : Matrix L I ℂ) (T : TC (Blocks I F)) :
    marginal (localCross A B T) = A * marginal T * Bᴴ := by
  ext l m
  rw [marginal_apply, block_localCross]
  simp only [map_sum, map_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    marginal_apply, smul_eq_mul, Finset.sum_mul, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem localCross_positive (A : Matrix L I ℂ) (T : TC (Blocks I F)) (hT : T.val.IsPositive) :
    (localCross A A T).val.IsPositive := hT.conj_adjoint (liftMatrix A)

theorem localCross_one [DecidableEq I] (T : TC (Blocks I F)) :
    localCross (1 : Matrix I I ℂ) 1 T = T := by
  apply Subtype.ext
  change liftMatrix 1 ∘L T.val ∘L (liftMatrix 1).adjoint = T.val
  ext v i
  simp

theorem localCross_comp {O : Type*} [Fintype O]
    (A B : Matrix L I ℂ) (C D : Matrix I O ℂ) (T : TC (Blocks O F)) :
    localCross A B (localCross C D T) = localCross (A * C) (B * D) T := by
  apply Subtype.ext
  change liftMatrix A ∘L (liftMatrix C ∘L T.val ∘L (liftMatrix D).adjoint) ∘L (liftMatrix B).adjoint =
    liftMatrix (A * C) ∘L T.val ∘L (liftMatrix (B * D)).adjoint
  rw [liftMatrix_mul, liftMatrix_mul, adjoint_comp]
  simp only [ContinuousLinearMap.comp_assoc]

end CVQKD.TraceClass
