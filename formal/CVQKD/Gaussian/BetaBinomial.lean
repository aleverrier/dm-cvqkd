import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Set Polynomial
open scoped BigOperators
namespace CVQKD.Gaussian

/-- The integer beta density occurring in the radial estimate. -/
def betaDensity (n j : ℕ) (t : ℝ) : ℝ := t ^ j * (1 - t) ^ (n - 4)

def betaIntegral (n j : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, betaDensity n j t

def betaTail (n j : ℕ) (η : ℝ) : ℝ := ∫ t in η..1, betaDensity n j t

def betaSurvival (n j : ℕ) (η : ℝ) : ℝ := betaTail n j η / betaIntegral n j

private def cumulativePolynomial (N j : ℕ) : ℝ[X] :=
  ∑ r ∈ Finset.range (j + 1), bernsteinPolynomial ℝ N r

private theorem cumulative_derivative (N j : ℕ) :
    (cumulativePolynomial N j).derivative =
      -(N : ℝ[X]) * bernsteinPolynomial ℝ (N - 1) j := by
  induction j with
  | zero => simp [cumulativePolynomial, bernsteinPolynomial.derivative_zero]
  | succ j ih =>
    have h : cumulativePolynomial N (j + 1) =
        cumulativePolynomial N j + bernsteinPolynomial ℝ N (j + 1) := by
      simp only [cumulativePolynomial, Finset.sum_range_succ]
    rw [h, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    ring

private theorem cumulative_eval_zero (N j : ℕ) :
    (cumulativePolynomial N j).eval 0 = 1 := by
  simp [cumulativePolynomial, Polynomial.eval_finsetSum, bernsteinPolynomial.eval_at_0]

private theorem cumulative_eval_one (N j : ℕ) (hj : j < N) :
    (cumulativePolynomial N j).eval 1 = 0 := by
  simp only [cumulativePolynomial, eval_finsetSum]
  apply Finset.sum_eq_zero
  intro r hr
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simp [bernsteinPolynomial.eval_at_1, ne_of_lt (hrj.trans_lt hj)]

@[fun_prop] theorem continuous_betaDensity (n j : ℕ) : Continuous (betaDensity n j) := by
  unfold betaDensity
  fun_prop

theorem intervalIntegrable_betaDensity (n j : ℕ) (a b : ℝ) :
    IntervalIntegrable (betaDensity n j) volume a b :=
  (continuous_betaDensity n j).intervalIntegrable a b

/-- Interval and open-set Lebesgue integrals agree for these continuous densities. -/
theorem betaIntegral_eq_integral_Ioo (n j : ℕ) :
    betaIntegral n j = ∫ t in Ioo (0 : ℝ) 1, betaDensity n j t := by
  rw [betaIntegral, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

theorem betaTail_eq_integral_Ioo (n j : ℕ) {η : ℝ} (hη : η ≤ 1) :
    betaTail n j η = ∫ t in Ioo η 1, betaDensity n j t := by
  rw [betaTail, intervalIntegral.integral_of_le hη, integral_Ioc_eq_integral_Ioo]

private theorem cumulative_hasDerivAt {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun t => (cumulativePolynomial (n + j - 3) j).eval t)
      (-((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ) * betaDensity n j t) t := by
  have h1 : n + j - 3 - 1 = n + j - 4 := by omega
  have h2 : n + j - 4 - j = n - 4 := by omega
  have hp := (cumulativePolynomial (n + j - 3) j).hasDerivAt t
  simp only [cumulative_derivative, eval_mul, eval_neg, eval_natCast, bernsteinPolynomial,
    eval_pow, eval_X, eval_sub, eval_one, h1, h2] at hp
  convert! hp using 1
  simp only [betaDensity]
  ring

private theorem coefficient_pos {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    0 < ((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ) := by
  apply mul_pos
  · exact_mod_cast (show 0 < n + j - 3 by omega)
  · exact_mod_cast Nat.choose_pos (show j ≤ n + j - 4 by omega)

private theorem coefficient_mul_tail {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (η : ℝ) :
    (((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)) * betaTail n j η =
      (cumulativePolynomial (n + j - 3) j).eval η := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := η) (b := 1) (fun t _ => cumulative_hasDerivAt hn j t)
    ((intervalIntegrable_betaDensity n j η 1).const_mul
      (-((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)))
  rw [cumulative_eval_one _ _ (by omega), zero_sub,
    intervalIntegral.integral_const_mul] at hftc
  change (-((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)) * betaTail n j η = _ at hftc
  nlinarith

/-- Exact complete integer beta integral, derived from imported Bernstein
polynomial derivative identities and the fundamental theorem of calculus. -/
theorem betaIntegral_eq_inv {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    betaIntegral n j =
      (((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ))⁻¹ := by
  have h := coefficient_mul_tail hn j 0
  rw [cumulative_eval_zero] at h
  change (((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)) * betaIntegral n j = 1 at h
  rw [← one_div]
  exact (eq_div_iff (ne_of_gt (coefficient_pos hn j))).2 (by nlinarith [h])

theorem betaIntegral_pos {n : ℕ} (hn : 4 ≤ n) (j : ℕ) : 0 < betaIntegral n j := by
  rw [betaIntegral_eq_inv hn j]
  exact inv_pos.mpr (coefficient_pos hn j)

/-- Exact beta/binomial survival identity, with the true interval integral on
the left. It also holds outside `[0,1]` as an identity of polynomials. -/
theorem betaSurvival_eq_binomial_sum {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (η : ℝ) :
    betaSurvival n j η =
      ∑ r ∈ Finset.range (j + 1),
        ((n + j - 3).choose r : ℝ) * η ^ r * (1 - η) ^ (n + j - 3 - r) := by
  rw [betaSurvival, betaIntegral_eq_inv hn j, div_inv_eq_mul, mul_comm,
    coefficient_mul_tail hn j η]
  simp [cumulativePolynomial, Polynomial.eval_finsetSum, bernsteinPolynomial]

private theorem bernstein_elevate_zero (N : ℕ) :
    bernsteinPolynomial ℝ (N + 1) 0 =
      (1 - X) * bernsteinPolynomial ℝ N 0 := by
  simp only [bernsteinPolynomial, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    mul_one, one_mul, Nat.sub_zero, pow_succ]
  ring

private theorem bernstein_elevate_succ (N r : ℕ) (hr : r < N) :
    bernsteinPolynomial ℝ (N + 1) (r + 1) =
      X * bernsteinPolynomial ℝ N r + (1 - X) * bernsteinPolynomial ℝ N (r + 1) := by
  have he : N - r = N - (r + 1) + 1 := by omega
  simp only [bernsteinPolynomial, Nat.choose_succ_succ, Nat.cast_add,
    Nat.add_sub_add_right, he, pow_succ]
  ring

private theorem cumulative_succ (N j : ℕ) :
    cumulativePolynomial N (j + 1) =
      cumulativePolynomial N j + bernsteinPolynomial ℝ N (j + 1) := by
  simp only [cumulativePolynomial, Finset.sum_range_succ]

private theorem cumulative_step (N j : ℕ) (hj : j < N) :
    cumulativePolynomial (N + 1) (j + 1) =
      cumulativePolynomial N j + (1 - X) * bernsteinPolynomial ℝ N (j + 1) := by
  induction j with
  | zero =>
    rw [cumulative_succ]
    simp only [cumulativePolynomial, zero_add, Finset.sum_range_one]
    rw [bernstein_elevate_zero, bernstein_elevate_succ N 0 hj]
    ring
  | succ j ih =>
    rw [cumulative_succ (N + 1) (j + 1), ih (by omega),
      bernstein_elevate_succ N (j + 1) hj, cumulative_succ N j]
    ring

private theorem betaSurvival_eq_cumulative {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (η : ℝ) :
    betaSurvival n j η = (cumulativePolynomial (n + j - 3) j).eval η := by
  rw [betaSurvival, betaIntegral_eq_inv hn j, div_inv_eq_mul, mul_comm,
    coefficient_mul_tail hn j η]

/-- Integer beta survival increases with its first shape parameter, with no
Gamma coupling or exceptional equal-shape case. -/
theorem betaSurvival_le_succ {n : ℕ} (hn : 4 ≤ n) (j : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    betaSurvival n j η ≤ betaSurvival n (j + 1) η := by
  have hN : n + (j + 1) - 3 = (n + j - 3) + 1 := by omega
  rw [betaSurvival_eq_cumulative hn j η, betaSurvival_eq_cumulative hn (j + 1) η,
    hN, cumulative_step (n + j - 3) j (by omega), eval_add, eval_mul]
  apply le_add_of_nonneg_right
  simp only [eval_sub, eval_one, eval_X, bernsteinPolynomial, eval_mul, eval_natCast,
    eval_pow, eval_sub, eval_one, eval_X]
  positivity

/-- The survival monotonicity used to replace every sector index by the cutoff. -/
theorem betaSurvival_mono {n : ℕ} (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Monotone (fun j => betaSurvival n j η) := by
  exact monotone_nat_of_le_succ (fun j => betaSurvival_le_succ hn j hη0 hη1)

/-- Positivity on the unit interval, independently of the shape restriction. -/
theorem betaDensity_nonneg (n j : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ betaDensity n j t := by
  unfold betaDensity
  positivity

theorem integrableOn_betaDensity_Ioo (n j : ℕ) (a b : ℝ) :
    IntegrableOn (betaDensity n j) (Ioo a b) volume :=
  (continuous_betaDensity n j).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem betaTail_nonneg (n j : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ betaTail n j η := by
  apply intervalIntegral.integral_nonneg hη1
  intro t ht
  exact betaDensity_nonneg n j (hη0.trans ht.1) ht.2

theorem betaSurvival_nonneg {n : ℕ} (hn : 4 ≤ n) (j : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : 0 ≤ betaSurvival n j η :=
  div_nonneg (betaTail_nonneg n j hη0 hη1) (betaIntegral_pos hn j).le

/-- The regularised incomplete beta integral used in the manuscript, with the
same complete integral as the survival denominator. -/
def regularizedBeta (n j : ℕ) (η : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..η, betaDensity n j t) / betaIntegral n j

/-- The survival ratio is literally one minus the regularised incomplete beta
integral; interval additivity proves the bridge, including all endpoints. -/
theorem betaSurvival_eq_one_sub_regularizedBeta {n : ℕ} (hn : 4 ≤ n)
    (j : ℕ) (η : ℝ) : betaSurvival n j η = 1 - regularizedBeta n j η := by
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_betaDensity n j 0 η) (intervalIntegrable_betaDensity n j η 1)
  change (∫ t in (0 : ℝ)..η, betaDensity n j t) + betaTail n j η = betaIntegral n j at hsum
  unfold betaSurvival regularizedBeta
  have hpos := (betaIntegral_pos hn j).ne'
  apply (div_eq_iff hpos).2
  field_simp
  linarith

end CVQKD.Gaussian
