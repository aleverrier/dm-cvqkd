import CVQKD.Invariant.Definitions
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Reindex

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace CVQKD.Invariant
open Matrix

/-- Explicit orbit normal form on an invertible top-left chart. The matrix h
has first two columns C and its remaining columns annihilate D under transpose.
No inverse occurs without a supplied unit. The complement may have size zero. -/
theorem block_orbit_section (m : ℕ) (a : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (b : Matrix (Fin 2) (Fin 2) ℂ) (c d : Matrix (Fin m) (Fin 2) ℂ)
    (M : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hM : (a : Matrix (Fin 2) (Fin 2) ℂ).transpose * b + c.transpose * d = M) :
    ∃ h : (Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ)ˣ,
      (h : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) * Matrix.fromRows 1 0 =
        Matrix.fromRows (a : Matrix (Fin 2) (Fin 2) ℂ) c ∧
      (h : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ).transpose * Matrix.fromRows b d =
        Matrix.fromRows (M : Matrix (Fin 2) (Fin 2) ℂ) 0 := by
  let h₀ : (Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ)ˣ :=
    { val := fromBlocks a 0 c 1
      inv := fromBlocks (↑a⁻¹) 0 (-c * ↑a⁻¹) 1
      val_inv := by
        simp [fromBlocks_multiply, Matrix.fromBlocks_one]
      inv_val := by
        simp [fromBlocks_multiply, Matrix.mul_assoc, Matrix.fromBlocks_one] }
  let N : Matrix (Fin 2) (Fin m) ℂ := -(↑M⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).transpose * d.transpose
  let s : (Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ)ˣ :=
    { val := fromBlocks 1 N 0 1
      inv := fromBlocks 1 (-N) 0 1
      val_inv := by simp [fromBlocks_multiply, Matrix.fromBlocks_one]
      inv_val := by simp [fromBlocks_multiply, Matrix.fromBlocks_one] }
  have hN : N.transpose * (M : Matrix (Fin 2) (Fin 2) ℂ) + d = 0 := by
    simp [N, Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨h₀ * s, ?_, ?_⟩
  · simp [h₀, s, Matrix.mul_assoc, fromBlocks_mul_fromRows]
  · simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    have hh : (h₀ : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ).transpose * fromRows b d =
        fromRows (M : Matrix (Fin 2) (Fin 2) ℂ) d := by
      simp [h₀, Matrix.fromBlocks_transpose, fromBlocks_mul_fromRows, hM]
    rw [hh]
    simpa only [s, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] using
      congrArg (fromRows (M : Matrix (Fin 2) (Fin 2) ℂ)) hN

end CVQKD.Invariant
