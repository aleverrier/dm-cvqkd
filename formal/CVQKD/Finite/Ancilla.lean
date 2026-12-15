import QuantumInfo.ForMathlib.Matrix
import Mathlib.Analysis.Matrix.Order

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix

namespace CVQKD.Finite

variable {X Q : Type*} [Fintype X] [Fintype Q] [DecidableEq X] [DecidableEq Q]

omit [DecidableEq Q] in
theorem traceLeft_local_filter (M : Matrix (X × Q) (X × Q) ℂ) (L : Matrix Q Q ℂ) :
    (((1 : Matrix X X ℂ) ⊗ₖ L) * M * ((1 : Matrix X X ℂ) ⊗ₖ L)ᴴ).traceLeft =
      L * M.traceLeft * Lᴴ := by
  ext i j
  simp [Matrix.traceLeft, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul, apply_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]

theorem local_filter_contraction (L : Matrix Q Q ℂ) (hL : Lᴴ * L ≤ 1) :
    (((1 : Matrix X X ℂ) ⊗ₖ L)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ L)) ≤ 1 := by
  have hsub : ((1 : Matrix X X ℂ) ⊗ₖ (1 - Lᴴ * L)) = 1 - ((1 : Matrix X X ℂ) ⊗ₖ (Lᴴ * L)) := by
    rw [show ((1 : Matrix X X ℂ) ⊗ₖ (1 - Lᴴ * L)) = (Matrix.kroneckerBilinear (R := ℂ) (1 : Matrix X X ℂ)) (1 - Lᴴ * L) from rfl, map_sub]
    exact congrArg (fun U => U - ((1 : Matrix X X ℂ) ⊗ₖ (Lᴴ * L))) Matrix.one_kronecker_one
  have h := (Matrix.PosSemidef.one (n := X) (R := ℂ)).kronecker
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hL))
  rw [← Matrix.nonneg_iff_posSemidef, hsub] at h
  simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_kronecker_one, sub_nonneg] using h

theorem trace_local_error (M : Matrix (X × Q) (X × Q) ℂ) (L : Matrix Q Q ℂ) :
    (((1 - ((1 : Matrix X X ℂ) ⊗ₖ L)) * M *
      (1 - ((1 : Matrix X X ℂ) ⊗ₖ L))ᴴ)).trace =
      ((1 - L) * M.traceLeft * (1 - L)ᴴ).trace := by
  rw [← Matrix.traceLeft_trace]
  have heq : (1 - ((1 : Matrix X X ℂ) ⊗ₖ L)) =
      ((1 : Matrix X X ℂ) ⊗ₖ (1 - L)) := by
    change 1 - ((1 : Matrix X X ℂ) ⊗ₖ L) =
      (Matrix.kroneckerBilinear (R := ℂ) (1 : Matrix X X ℂ)) (1 - L)
    rw [map_sub]
    exact congrArg (fun U => U - ((1 : Matrix X X ℂ) ⊗ₖ L)) Matrix.one_kronecker_one.symm
  rw [heq, traceLeft_local_filter]

end CVQKD.Finite
