import CVQKD.Energy.GammaTail

/-! Squared-radius substitution for the actual Gaussian optical ball.
The closed radial boundary and the inclusive photon cutoff are kept explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace CVQKD.Energy

def radialBallIntegral (m k : ℕ) (R : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (2 * m - 1 + k) *
    (if r ^ 2 ≤ R then Real.exp (-r ^ 2) else 0)

/-- Exact `t=r²` substitution; the point `t=0` has zero Lebesgue measure. -/
theorem radialBallIntegral_diagonal {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (R : ℝ) :
    radialBallIntegral m (2 * L) R = (1 / 2 : ℝ) *
      ∫ t in Icc 0 R, Real.exp (-t) * t ^ (m + L - 1) := by
  let k := m + L - 1
  let f : ℝ → ℝ := (Iic R).indicator (fun t => Real.exp (-t) * t ^ k)
  have hs := integral_comp_rpow_Ioi f (p := 2) (by norm_num)
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul] at hs
  have hr : (∫ t in Ioi (0 : ℝ), f t) =
      ∫ t in Icc 0 R, Real.exp (-t) * t ^ k := by
    dsimp only [f]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, ← integral_Icc_eq_integral_Ioc]
  have hn : 2 * m - 1 + 2 * L = 2 * k + 1 := by dsimp [k]; omega
  have hp (r : ℝ) : (2 * r) * f (r ^ 2) =
      2 * (r ^ (2 * m - 1 + 2 * L) *
        (if r ^ 2 ≤ R then Real.exp (-r ^ 2) else 0)) := by
    rw [hn]
    by_cases hb : r ^ 2 ≤ R
    · simp only [f, Set.indicator, mem_Iic, if_pos hb, pow_add, pow_one, pow_mul]
      ring
    · simp only [f, Set.indicator, mem_Iic, if_neg hb, mul_zero]
  simp_rw [hp] at hs
  rw [integral_const_mul, hr] at hs
  change 2 * radialBallIntegral m (2 * L) R = _ at hs
  change radialBallIntegral m (2 * L) R = (1 / 2 : ℝ) *
    ∫ t in Icc 0 R, Real.exp (-t) * t ^ k
  linarith

/-- The normalized diagonal radial factor is the existing Gamma CDF. -/
theorem radialBallIntegral_eq_tail {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (R : ℝ) :
    radialBallIntegral m (2 * L) R =
      ((m + L - 1).factorial : ℝ) / 2 * photonBallTail m L R := by
  rw [radialBallIntegral_diagonal hm, photonBallTail_eq_integral hm]
  have hf : ((m + L - 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (m + L - 1)
  field_simp

end CVQKD.Energy
