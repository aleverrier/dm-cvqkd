import CVQKD.Gaussian.BetaBinomial
import Mathlib.Probability.Distributions.Binomial

/-! A thin probability interpretation of the proved integer beta survival.
This reuses Mathlib's actual binomial distribution and its singleton masses.
No Chernoff bound or operator conclusion is asserted here. -/

noncomputable section
open MeasureTheory Set
namespace CVQKD.Gaussian

/-- The integer beta survival is the actual inclusive lower-tail probability
of the existing binomial measure, including both parameter endpoints. -/
theorem betaSurvival_eq_binomial_cdf {n : ℕ} (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    betaSurvival n K η =
      (ProbabilityTheory.binomial (n + K - 3) ⟨η, ⟨hη0, hη1⟩⟩).real (Iic K) := by
  have hset : (↑(Finset.range (K + 1)) : Set ℕ) = Iic K := by
    ext k
    simp only [Finset.mem_coe, Finset.mem_range, mem_Iic, Nat.lt_succ_iff]
  rw [betaSurvival_eq_binomial_sum hn K η, ← hset, ← sum_measureReal_singleton]
  simp only [ProbabilityTheory.binomial_real_singleton]

/-- Exact probability interpretation of the manuscript's `1 − I_eta` term. -/
theorem one_sub_regularizedBeta_eq_binomial_cdf {n : ℕ} (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    1 - regularizedBeta n K η =
      (ProbabilityTheory.binomial (n + K - 3) ⟨η, ⟨hη0, hη1⟩⟩).real (Iic K) := by
  rw [← betaSurvival_eq_one_sub_regularizedBeta hn K η]
  exact betaSurvival_eq_binomial_cdf hn K hη0 hη1

end CVQKD.Gaussian
