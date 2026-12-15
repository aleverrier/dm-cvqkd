import CVQKD.Energy.Definitions
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The exact integer-shape Gamma tail, using the pinned Gamma probability
measure and its CDF. Only the scalar integral and recurrence needed by the
actual optical ball calculation are developed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory Set ProbabilityTheory
namespace CVQKD.Energy

theorem gammaPDFReal_nat_succ (k : ℕ) (t : ℝ) :
    gammaPDFReal ((k : ℝ) + 1) 1 t =
      (Ici (0 : ℝ)).indicator
        (fun x => (k.factorial : ℝ)⁻¹ * (Real.exp (-x) * x ^ k)) t := by
  by_cases ht : 0 ≤ t
  · simp only [gammaPDFReal, Set.indicator, Set.mem_Ici, if_pos ht,
      Real.one_rpow, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
      Real.rpow_natCast, one_mul, one_div]
    ring
  · simp only [gammaPDFReal, Set.indicator, Set.mem_Ici, if_neg ht]

/-- The CDF is exactly the probability of the closed lower interval. -/
theorem photonBallTail_eq_probability {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (R : ℝ) :
    photonBallTail m L R = (gammaMeasure (m + L) 1).real (Iic R) := by
  have hs : (0 : ℝ) < (m : ℝ) + (L : ℝ) := by exact_mod_cast (show 0 < m + L by omega)
  let := isProbabilityMeasure_gammaMeasure hs (by norm_num : (0 : ℝ) < 1)
  exact cdf_eq_real _ _

theorem photonBallTail_nonneg (m L : ℕ) (R : ℝ) : 0 ≤ photonBallTail m L R :=
  cdf_nonneg _ _

theorem photonBallTail_le_one (m L : ℕ) (R : ℝ) : photonBallTail m L R ≤ 1 :=
  cdf_le_one _ _

/-- Exact scalar integral, including the lower and upper endpoints. -/
theorem photonBallTail_eq_integral {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (R : ℝ) :
    photonBallTail m L R = ((m + L - 1).factorial : ℝ)⁻¹ *
      ∫ t in Icc 0 R, Real.exp (-t) * t ^ (m + L - 1) := by
  have hs : (0 : ℝ) < (m : ℝ) + (L : ℝ) := by exact_mod_cast (show 0 < m + L by omega)
  rw [photonBallTail, cdf_gammaMeasure_eq_integral hs (by norm_num)]
  have he : (m : ℝ) + (L : ℝ) = ((m + L - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ m + L by omega)).symm
  rw [he]
  simp_rw [gammaPDFReal_nat_succ]
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Iic, integral_const_mul]

/-- The full scalar integral is the factorial, inherited from Mathlib Gamma. -/
theorem integral_exp_neg_mul_pow_Ioi (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ k) = k.factorial := by
  have h := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (k : ℝ) + 1)
  rw [Real.Gamma_nat_eq_factorial] at h
  simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using h.symm

theorem integrableOn_exp_neg_mul_pow_Ioi (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ k) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_exp_neg_mul_pow_Ioi]
  exact_mod_cast Nat.factorial_ne_zero k

theorem photonBallTail_eq_intervalIntegral {m : ℕ} (hm : 1 ≤ m)
    (L : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    photonBallTail m L R = ((m + L - 1).factorial : ℝ)⁻¹ *
      ∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ (m + L - 1) := by
  rw [photonBallTail_eq_integral hm, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hR]

theorem integral_exp_neg_mul_pow_succ (k : ℕ) (R : ℝ) :
    (∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ (k + 1)) =
      (k + 1 : ℝ) * (∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ k) -
        Real.exp (-R) * R ^ (k + 1) := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ (k + 1) * Real.exp (-x))
      ((k + 1 : ℝ) * (Real.exp (-t) * t ^ k) - Real.exp (-t) * t ^ (k + 1)) t := by
    convert! ((hasDerivAt_id t).pow (k + 1)).mul ((hasDerivAt_id t).neg.exp) using 1
    norm_num
    ring
  have hi (j : ℕ) : IntervalIntegrable (fun t : ℝ => Real.exp (-t) * t ^ j) volume 0 R :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t) * t ^ j)).intervalIntegrable 0 R
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hi k).const_mul (k + 1 : ℝ) |>.sub (hi (k + 1)))
  rw [intervalIntegral.integral_sub ((hi k).const_mul (k + 1 : ℝ)) (hi (k + 1)),
    intervalIntegral.integral_const_mul] at hh
  simp only [zero_pow (by omega : k + 1 ≠ 0), zero_mul, sub_zero] at hh
  linarith

/-- Increasing the photon degree removes exactly the next nonnegative
Poisson-series term. The Gamma shape is `m+L`, not `m+L+1`. -/
theorem photonBallTail_succ {m : ℕ} (hm : 1 ≤ m) (L : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    photonBallTail m (L + 1) R = photonBallTail m L R -
      Real.exp (-R) * R ^ (m + L) / ((m + L).factorial : ℝ) := by
  rw [photonBallTail_eq_intervalIntegral hm _ hR, photonBallTail_eq_intervalIntegral hm _ hR]
  let k := m + L - 1
  have hk : m + L = k + 1 := by dsimp [k]; omega
  have hk' : m + (L + 1) - 1 = k + 1 := by dsimp [k]; omega
  change ((m + (L + 1) - 1).factorial : ℝ)⁻¹ *
    (∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ (m + (L + 1) - 1)) =
    (k.factorial : ℝ)⁻¹ * (∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ k) -
      Real.exp (-R) * R ^ (m + L) / ((m + L).factorial : ℝ)
  rw [hk', hk, integral_exp_neg_mul_pow_succ]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem photonBallTail_antitone {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R) :
    Antitone (fun L : ℕ => photonBallTail m L R) := by
  apply antitone_nat_of_succ_le
  intro L
  rw [photonBallTail_succ hm L hR]
  exact sub_le_self _ (by positivity)

@[simp] theorem photonBallTail_zero {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    photonBallTail m L 0 = 0 := by
  rw [photonBallTail_eq_intervalIntegral hm L le_rfl]
  simp

end CVQKD.Energy
