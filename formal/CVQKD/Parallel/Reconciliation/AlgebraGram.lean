import CVQKD.Parallel.Reconciliation.AlgebraTable

noncomputable section

open scoped BigOperators Matrix
open Matrix WithLp

namespace CVQKD.Parallel.Reconciliation

/-- Matrix action with the genuine Euclidean norm, not the function-space sup norm. -/
abbrev act (M : BlockMatrix) : Block →ₗ[ℝ] Block := Matrix.toLpLin 2 2 M

@[simp] theorem act_apply (M : BlockMatrix) (v : Block) (i : Fin 8) :
    act M v i = ∑ j, M i j * v j := rfl

/-- The matrix whose columns are `A_i v`. -/
def frame (v : Block) : BlockMatrix := fun row i => act (A i) v row

/-- The exact announced coefficients `alpha_i = u^T A_i v`. -/
def alpha (u v : Block) : Block := act (frame v)ᵀ u

/-- The literal weighted matrix `R_beta = sum_i beta_i A_i`. -/
def R (β : Block) : BlockMatrix := ∑ i, β i • A i

/-- The fixed-target map has rows `u^T A_i`. -/
def fixedTargetMatrix (u : Block) : BlockMatrix :=
  fun i col => ∑ row, u row * A i row col

@[simp] theorem alpha_apply (u v : Block) (i : Fin 8) :
    alpha u v i = ∑ row, u row * act (A i) v row := by
  simp [alpha, frame, act_apply, mul_comm]

theorem alpha_eq_fixedTarget (u v : Block) :
    alpha u v = act (fixedTargetMatrix u) v := by
  ext i
  simp only [alpha_apply, act_apply, fixedTargetMatrix, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

set_option maxHeartbeats 8000000 in
/-- Both matrix factors are the actual signed-table frame. -/
theorem frame_mul_transpose (v : Block) :
    frame v * (frame v)ᵀ = (‖v‖ ^ 2) • (1 : BlockMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, act_apply, A, integerA, signedColumns, Matrix.mul_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 8000000 in
/-- All weighted matrices have the exact norm identity from the manuscript. -/
theorem R_transpose_mul (β : Block) :
    (R β)ᵀ * R β = (‖β‖ ^ 2) • (1 : BlockMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, A, integerA, signedColumns, Matrix.mul_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 8000000 in
/-- Orthogonality of the fixed-target matrix, without a spherical-law assumption. -/
theorem fixedTarget_transpose_mul (u : Block) :
    (fixedTargetMatrix u)ᵀ * fixedTargetMatrix u = (‖u‖ ^ 2) • (1 : BlockMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fixedTargetMatrix, A, integerA, signedColumns, Matrix.mul_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;> ring



/- Actual axiom closure for each completed statement in this module. -/
#print axioms act_apply
#print axioms alpha_apply
#print axioms alpha_eq_fixedTarget
#print axioms frame_mul_transpose
#print axioms R_transpose_mul
#print axioms fixedTarget_transpose_mul

end CVQKD.Parallel.Reconciliation
