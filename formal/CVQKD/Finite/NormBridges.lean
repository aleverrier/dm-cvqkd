import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import QuantumInfo.ForMathlib.HermitianMat.Schatten
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace CVQKD.Finite

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem schattenNorm_one_eq_traceNorm (M : Matrix n n ℂ) :
    schattenNorm M 1 = M.traceNorm := by
  rw [schattenNorm_eq_sum_singularValues_rpow M (by norm_num),
    Matrix.traceNorm_eq_sum_singularValues]
  norm_num

theorem schattenNorm_two_eq_sqrt_trace (M : Matrix n n ℂ) :
    schattenNorm M 2 = Real.sqrt (Mᴴ * M).trace.re := by
  simp only [schattenNorm, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  have hid : (Matrix.isHermitian_mul_conjTranspose_self M.conjTranspose).cfc
      (fun x => x) = Mᴴ * M := by
    simpa only [Matrix.IsHermitian.cfc, Function.comp_def, Matrix.conjTranspose_conjTranspose]
      using (Matrix.isHermitian_mul_conjTranspose_self M.conjTranspose).spectral_theorem.symm
  rw [hid]
  exact (Real.sqrt_eq_rpow _).symm

theorem traceNorm_mul_le_sqrt_trace (M N : Matrix n n ℂ) :
    (M * N).traceNorm ≤
      Real.sqrt (Mᴴ * M).trace.re * Real.sqrt (Nᴴ * N).trace.re := by
  simpa only [schattenNorm_one_eq_traceNorm, schattenNorm_two_eq_sqrt_trace] using
    (schattenNorm_mul_le M N (r := 1) (p := 2) (q := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))

end CVQKD.Finite
