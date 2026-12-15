import CVQKD.Resolution.FunctionalCalculus
import CVQKD.Resolution.Measure
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
open Matrix Polynomial PowerSeries
open scoped ComplexOrder MatrixOrder
namespace CVQKD.Resolution
open CVQKD.Fock CVQKD.FockKernelSeries

theorem normalizingDeterminant_conjTranspose (A : ParameterMatrix) :
    normalizingDeterminant A.conjTranspose = normalizingDeterminant A := by
  rw [normalizingDeterminant_eq_re_det, normalizingDeterminant_eq_re_det,
    conjTranspose_conjTranspose, det_one_sub_mul_comm]

theorem conjTranspose_mem_matrixBall_iff (A : ParameterMatrix) :
    A.conjTranspose ∈ matrixBall ↔ A ∈ matrixBall := by
  rw [matrixBall_eq_trace_det]
  simp only [Set.mem_ofPred_eq, conjTranspose_conjTranspose,
    normalizingDeterminant_conjTranspose, trace_sub]
  rw [trace_mul_comm A.conjTranspose A]

private theorem hasSum_poly (p : Polynomial ℂ) :
    HasSum (fun k : ℕ => p.coeff k) (p.eval 1) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := p.support) (fun k hk => (show p.coeff k = 0 by
      simpa only [Polynomial.mem_support_iff, not_not] using hk))
  simpa [Polynomial.eval_eq_sum, Polynomial.sum] using h

/-- Convergence of the already checked physical kernel rules out a pole in
the mixed determinant on the open matrix ball, even when A or B is singular. -/
theorem mixed_det_ne_zero (A B : ParameterMatrix)
    (hA : A ∈ matrixBall) (hB : B ∈ matrixBall) :
    (1 - A.conjTranspose * B).det ≠ 0 := by
  let T := (A.conjTranspose * B).trace
  let D := (A.conjTranspose * B).det
  let p : Polynomial ℂ := 1 - Polynomial.C T * Polynomial.X + Polynomial.C D * Polynomial.X ^ 2
  have hp : (p : PowerSeries ℂ) = quadratic T D := by simp [p, quadratic]
  have hq : HasSum (fun k => PowerSeries.coeff k (quadratic T D)) (1 - T + D) := by
    simpa only [← hp, Polynomial.coeff_coe, p, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, one_pow, mul_one] using hasSum_poly p
  have hs := (summable_mixed_kernelCoeff 1 (by omega) A B hA hB).hasSum
  have he := hasSum_sum_range_mul_of_summable_norm hq.summable.norm hs.summable.norm
  rw [hq.tsum_eq, hs.tsum_eq] at he
  have he' : HasSum (fun k => PowerSeries.coeff k
      (quadratic T D * kernelSeries 1 T D))
      ((1 - T + D) * ∑' k, kernelCoeff 1 T D k) := by
    simpa only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      kernelCoeff] using he
  have hprod : quadratic T D * kernelSeries 1 T D = 1 := by
    simp only [kernelSeries, pow_one]
    exact PowerSeries.mul_inv_cancel _ (by simp)
  rw [hprod] at he'
  have h1 : HasSum (fun k => PowerSeries.coeff k (1 : PowerSeries ℂ)) 1 := by
    simpa only [← Polynomial.coe_one, Polynomial.coeff_coe, Polynomial.eval_one]
      using hasSum_poly (1 : Polynomial ℂ)
  have hne : 1 - T + D ≠ 0 := by
    intro hz
    have h := he'.unique h1
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have hd : (1 - A.conjTranspose * B).det = 1 - T + D := by
    have h := Matrix.eval_charpoly (A.conjTranspose * B) 1
    rw [Matrix.charpoly_fin_two] at h
    simpa [T, D] using h.symm
  rwa [hd]

theorem mixed_isUnit (A B : ParameterMatrix)
    (hA : A ∈ matrixBall) (hB : B ∈ matrixBall) :
    IsUnit (1 - A.conjTranspose * B) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mixed_det_ne_zero A B hA hB))

def leftDefect (A : ParameterMatrix) : ParameterMatrix := 1 - A * A.conjTranspose
def rightDefect (A : ParameterMatrix) : ParameterMatrix := 1 - A.conjTranspose * A
def leftRoot (A : ParameterMatrix) : ParameterMatrix := CFC.sqrt (leftDefect A)
def rightRoot (A : ParameterMatrix) : ParameterMatrix := CFC.sqrt (rightDefect A)

theorem leftRoot_mul_self (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    leftRoot A * leftRoot A = leftDefect A :=
  CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg

theorem rightRoot_mul_self (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    rightRoot A * rightRoot A = rightDefect A := by
  have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
  have h' : (rightDefect A).PosDef := by simpa [matrixBall, rightDefect] using h
  exact CFC.sqrt_mul_sqrt_self _ h'.posSemidef.nonneg

theorem leftRoot_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    leftRoot A * A = A * rightRoot A := by
  apply defect_sqrt_intertwining A hA.posSemidef
  have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
  simpa [matrixBall] using h.posSemidef

theorem leftRoot_hermitian (A : ParameterMatrix) : (leftRoot A).IsHermitian :=
  (CFC.sqrt_nonneg (leftDefect A)).posSemidef.isHermitian

theorem rightRoot_hermitian (A : ParameterMatrix) : (rightRoot A).IsHermitian :=
  (CFC.sqrt_nonneg (rightDefect A)).posSemidef.isHermitian

theorem leftRoot_isUnit (A : ParameterMatrix) (hA : A ∈ matrixBall) : IsUnit (leftRoot A) := by
  have h : IsUnit ((leftRoot A).det ^ 2) := by
    rw [pow_two, ← Matrix.det_mul, leftRoot_mul_self A hA]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr ((isUnit_pow_iff (by omega)).mp h)

theorem rightRoot_isUnit (A : ParameterMatrix) (hA : A ∈ matrixBall) : IsUnit (rightRoot A) := by
  have h : IsUnit ((rightRoot A).det ^ 2) := by
    rw [pow_two, ← Matrix.det_mul, rightRoot_mul_self A hA]
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
    simpa [matrixBall, rightDefect] using h.isUnit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr ((isUnit_pow_iff (by omega)).mp h)

end CVQKD.Resolution
