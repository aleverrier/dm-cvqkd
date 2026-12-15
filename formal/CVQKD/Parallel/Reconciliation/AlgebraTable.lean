import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Literal dimension-eight reconciliation algebra

The signed columns below are exactly the table in the v0.5 manuscript,
Section 8. No octonion convention is used to choose or change a sign.
Finite integer identities are checked by ordinary kernel reduction. Polynomial
identities over the reals are checked by `ring`, not numerical evaluation.
-/

noncomputable section

open scoped BigOperators Matrix
open Matrix WithLp

namespace CVQKD.Parallel.Reconciliation

abbrev Block := EuclideanSpace ℝ (Fin 8)
abbrev BlockMatrix := Matrix (Fin 8) (Fin 8) ℝ
abbrev TargetBits := Fin 8 → Bool

/-- Entry `-k` means that the specified column is minus standard basis vector `k`.
The displayed indices in the manuscript are one-based; Lean matrix indices are zero-based. -/
def signedColumns : Fin 8 → Fin 8 → ℤ :=
  ![![1, 2, 3, 4, 5, 6, 7, 8],
    ![2, -1, 4, -3, 6, -5, -8, 7],
    ![3, -4, -1, 2, 7, 8, -5, -6],
    ![4, 3, -2, -1, 8, -7, 6, -5],
    ![5, -6, -7, -8, -1, 2, 3, 4],
    ![6, 5, -8, 7, -2, -1, -4, 3],
    ![7, 8, 5, -6, -3, 4, -1, -2],
    ![8, -7, 6, 5, -4, -3, 2, -1]]

/-- Integer signed permutation matrices, before the faithful cast to the reals. -/
def integerA (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ := fun row col =>
  if signedColumns i col = (row.val : ℤ) + 1 then 1
  else if signedColumns i col = -((row.val : ℤ) + 1) then -1 else 0

/-- The manuscript's literal real signed matrices. -/
def A (i : Fin 8) : BlockMatrix := (Int.castRingHom ℝ).mapMatrix (integerA i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Exact integer column Clifford identities. -/
theorem integerA_clifford : ∀ i j : Fin 8,
    (integerA i)ᵀ * integerA j + (integerA j)ᵀ * integerA i =
      if i = j then (2 : ℕ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) else 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Exact integer row Clifford identities, needed for the fixed-target rotation. -/
theorem integerA_row_clifford : ∀ i j : Fin 8,
    integerA i * (integerA j)ᵀ + integerA j * (integerA i)ᵀ =
      if i = j then (2 : ℕ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) else 0 := by
  decide

/-- The literal column Clifford identity over the reals. -/
theorem A_clifford (i j : Fin 8) :
    (A i)ᵀ * A j + (A j)ᵀ * A i =
      if i = j then (2 : ℕ) • (1 : BlockMatrix) else 0 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (integerA_clifford i j)
  have ht (k : Fin 8) : (Int.castRingHom ℝ).mapMatrix (integerA k)ᵀ = (A k)ᵀ := by
    ext r c
    rfl
  have hb (k : Fin 8) : (Int.castRingHom ℝ).mapMatrix (integerA k) = A k := rfl
  simpa only [map_add, map_mul, map_nsmul, map_one, map_zero, apply_ite, ht, hb] using h

/-- The corresponding row Clifford identity over the reals. -/
theorem A_row_clifford (i j : Fin 8) :
    A i * (A j)ᵀ + A j * (A i)ᵀ =
      if i = j then (2 : ℕ) • (1 : BlockMatrix) else 0 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (integerA_row_clifford i j)
  have ht (k : Fin 8) : (Int.castRingHom ℝ).mapMatrix (integerA k)ᵀ = (A k)ᵀ := by
    ext r c
    rfl
  have hb (k : Fin 8) : (Int.castRingHom ℝ).mapMatrix (integerA k) = A k := rfl
  simpa only [map_add, map_mul, map_nsmul, map_one, map_zero, apply_ite, ht, hb] using h

@[simp] theorem A_zero : A 0 = 1 := by
  have h : integerA 0 = 1 := by decide
  simp [A, h]


/-- Every literal signed matrix is orthogonal. -/
theorem A_orthogonal (i : Fin 8) : (A i)ᵀ * A i = (1 : BlockMatrix) := by
  ext row col
  have h := congrArg (fun M : BlockMatrix => M row col) (A_clifford i i)
  simp only [Matrix.add_apply] at h
  by_cases hrc : row = col <;>
    simp [nsmul_eq_mul, Matrix.one_apply, hrc] at h ⊢ <;> linarith

/-- The rows are orthonormal as well as the columns. -/
theorem A_row_orthogonal (i : Fin 8) : A i * (A i)ᵀ = (1 : BlockMatrix) :=
  mul_eq_one_comm.1 (A_orthogonal i)

/-- Skew symmetry of each non-identity signed matrix. -/
theorem A_skew (i : Fin 8) (hi : i ≠ 0) : (A i)ᵀ = -A i := by
  have h := A_clifford i 0
  simp only [hi, if_false, A_zero, Matrix.transpose_one, mul_one, one_mul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The non-identity matrices square to minus the identity. -/
theorem A_square (i : Fin 8) (hi : i ≠ 0) : A i * A i = -(1 : BlockMatrix) := by
  have h := A_orthogonal i
  rw [A_skew i hi, neg_mul] at h
  have hn := congrArg Neg.neg h
  simpa only [neg_neg] using hn


/- Actual axiom closure for each completed statement in this module. -/
#print axioms integerA_clifford
#print axioms integerA_row_clifford
#print axioms A_clifford
#print axioms A_row_clifford
#print axioms A_zero
#print axioms A_orthogonal
#print axioms A_row_orthogonal
#print axioms A_skew
#print axioms A_square

end CVQKD.Parallel.Reconciliation
