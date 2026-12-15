import CVQKD.Gaussian.BetaBinomial
import Mathlib.Data.Nat.Choose.Basic

/-! Exact binomial/beta normalization in the manuscript's radial sector bound.
This is a scalar result using actual interval integrals; it makes no claim about
the Fock-space resolution or operator domination theorem. -/

noncomputable section
namespace CVQKD.Gaussian

private theorem choose_shift_three (m j : ℕ) :
    (m + j + 3).choose j * (m + 3) * (m + 2) * (m + 1) =
      (m + j).choose j * (m + j + 1) * (m + j + 2) * (m + j + 3) := by
  have h1 : (m + j).choose j * (m + j + 1) = (m + j + 1).choose j * (m + 1) := by
    simpa only [show m + j + 1 - j = m + 1 by omega] using Nat.choose_mul_succ_eq (m + j) j
  have h2 : (m + j + 1).choose j * (m + j + 2) = (m + j + 2).choose j * (m + 2) := by
    simpa only [show m + j + 1 + 1 = m + j + 2 by omega,
      show m + j + 2 - j = m + 2 by omega] using Nat.choose_mul_succ_eq (m + j + 1) j
  have h3 : (m + j + 2).choose j * (m + j + 3) = (m + j + 3).choose j * (m + 3) := by
    simpa only [show m + j + 2 + 1 = m + j + 3 by omega,
      show m + j + 3 - j = m + 3 by omega] using Nat.choose_mul_succ_eq (m + j + 2) j
  calc
    (m + j + 3).choose j * (m + 3) * (m + 2) * (m + 1) =
        ((m + j + 2).choose j * (m + j + 3)) * (m + 2) * (m + 1) := by rw [← h3]
    _ = ((m + j + 2).choose j * (m + 2)) * (m + j + 3) * (m + 1) := by ring
    _ = ((m + j + 1).choose j * (m + j + 2)) * (m + j + 3) * (m + 1) := by rw [← h2]
    _ = ((m + j + 1).choose j * (m + 1)) * (m + j + 2) * (m + j + 3) := by ring
    _ = ((m + j).choose j * (m + j + 1)) * (m + j + 2) * (m + j + 3) := by rw [← h1]

/-- The exact binomial/beta cancellation used by the manuscript radial bound.
All beta integrals here are actual interval integrals. -/
theorem choose_mul_betaIntegral {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    ((n + j - 1).choose j : ℝ) * betaIntegral n j =
      (((n : ℝ) + j - 1) * ((n : ℝ) + j - 2)) /
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  rw [betaIntegral_eq_inv hn j]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have he1 : 4 + m + j - 1 = m + j + 3 := by omega
  have he3 : 4 + m + j - 3 = m + j + 1 := by omega
  have he4 : 4 + m + j - 4 = m + j := by omega
  rw [he1, he3, he4]
  have hc : (0 : ℝ) < ((m + j).choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left j m)
  have hnat := choose_shift_three m j
  have hcast : ((m + j + 3).choose j : ℝ) * ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) =
      ((m + j).choose j : ℝ) * ((m : ℝ) + j + 1) * ((m : ℝ) + j + 2) * ((m : ℝ) + j + 3) := by
    exact_mod_cast hnat
  push_cast
  rw [← div_eq_mul_inv]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd : 0 < ((4 : ℝ) + m - 1) * (4 + m - 2) * (4 + m - 3) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  apply (div_eq_div_iff (by positivity) (ne_of_gt hd)).2
  nlinarith [hcast]

end CVQKD.Gaussian
