import CVQKD.Fock.KernelSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Evaluation of the actual scalar kernel coefficients.
The mixed evaluation theorem exposes its summability hypothesis; the
two-root theorem proves summability under strict scalar norm bounds.
No physical Fock overlap or invariant-space identification is assumed. -/

namespace CVQKD.FockKernelSeries
open PowerSeries

private theorem hasSum_polynomial_coeff (p : Polynomial ℂ) :
    HasSum (fun k : ℕ => p.coeff k) (p.eval 1) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := p.support)
    (fun k hk => (show p.coeff k = 0 by
      simpa only [Polynomial.mem_support_iff, not_not] using hk))
  simpa [Polynomial.eval_eq_sum, Polynomial.sum] using h

private theorem hasSum_coeff_mul {f g : PowerSeries ℂ} {a b : ℂ}
    (hf : HasSum (fun k => coeff k f) a) (hg : HasSum (fun k => coeff k g) b) :
    HasSum (fun k => coeff k (f * g)) (a * b) := by
  have h := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq, hg.tsum_eq] at h
  simpa only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using h

/-- Evaluating the coefficient sum needs only its actual convergence.
The inverse identity is multiplied by a finite polynomial; no spectral-root
or invertibility assumption at the evaluation point is introduced. -/
theorem kernelCoeff_sum_eq {n : ℕ} {T D S : ℂ}
    (hS : HasSum (kernelCoeff n T D) S) : S = (1 - T + D)⁻¹ ^ n := by
  let p : Polynomial ℂ := 1 - Polynomial.C T * Polynomial.X +
    Polynomial.C D * Polynomial.X ^ 2
  have hp : (p : PowerSeries ℂ) = quadratic T D := by simp [p, quadratic]
  have hq : HasSum (fun k => coeff k (quadratic T D ^ n)) ((1 - T + D) ^ n) := by
    have h := hasSum_polynomial_coeff (p ^ n)
    simpa only [← hp, ← Polynomial.coe_pow, Polynomial.coeff_coe,
      Polynomial.eval_pow, p, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, one_pow, mul_one] using h
  have hprod : quadratic T D ^ n * kernelSeries n T D = 1 := by
    rw [kernelSeries, ← mul_pow, PowerSeries.mul_inv_cancel _ (by simp), one_pow]
  have h := hasSum_coeff_mul hq hS
  rw [hprod] at h
  have h1 : HasSum (fun k => coeff k (1 : PowerSeries ℂ)) 1 := by
    simpa only [← Polynomial.coe_one, Polynomial.coeff_coe, Polynomial.eval_one]
      using hasSum_polynomial_coeff (1 : Polynomial ℂ)
  have heq := h.unique h1
  simpa only [inv_pow] using (inv_eq_of_mul_eq_one_right heq).symm

/-- Summability is enough to determine the sum of the actual kernel series. -/
theorem tsum_kernelCoeff_eq {n : ℕ} {T D : ℂ}
    (h : Summable (kernelCoeff n T D)) :
    (∑' k, kernelCoeff n T D k) = (1 - T + D)⁻¹ ^ n :=
  kernelCoeff_sum_eq h.hasSum

private theorem hasSum_linear_kernel (d : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => ((d + k).choose k : ℂ) * x ^ k) ((1 - x)⁻¹ ^ (d + 1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one d hx
  have hcoeff (k : ℕ) : ((d + k).choose k : ℂ) = ((k + d).choose d : ℂ) := by
    rw [Nat.add_comm d k, Nat.choose_symm_add]
  simpa only [hcoeff, one_div, inv_pow] using h

/-- Actual convergence and evaluation for two strict-contraction roots.
The positive exponent `d+1` includes the one-copy case; roots may vanish or
coincide. There is no unproved convergence premise in this statement. -/
theorem hasSum_kernelCoeff_roots (d : ℕ) {x y : ℂ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (kernelCoeff (d + 1) (x + y) (x * y))
      (((1 - x) * (1 - y))⁻¹ ^ (d + 1)) := by
  have hxs := hasSum_linear_kernel d hx
  have hys := hasSum_linear_kernel d hy
  have h := hasSum_sum_range_mul_of_summable_norm hxs.summable.norm hys.summable.norm
  rw [hxs.tsum_eq, hys.tsum_eq] at h
  convert! h using 1
  · funext k
    rw [kernelCoeff_eq_binomial_convolution]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · rw [mul_inv, mul_pow]

/-- The same convergence statement indexed by an arbitrary positive copy count. -/
theorem hasSum_kernelCoeff_roots_of_pos {n : ℕ} (hn : 0 < n) {x y : ℂ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (kernelCoeff n (x + y) (x * y)) (((1 - x) * (1 - y))⁻¹ ^ n) := by
  cases n with
  | zero => omega
  | succ d => exact hasSum_kernelCoeff_roots d hx hy

end CVQKD.FockKernelSeries
