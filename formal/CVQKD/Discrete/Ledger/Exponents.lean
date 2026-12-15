import CVQKD.Discrete.Ledger.Binomial
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem real_exp_lower (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    2.71828^k * (∑ i ∈ Finset.range d, r^i / (i.factorial : ℝ)) ≤ Real.exp (k+r) := by
  have he : Real.exp (k:ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul,mul_one]
  rw [Real.exp_add,he]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.exp_one_gt_d9] : (2.71828:ℝ) ≤ Real.exp 1) k)
    (Real.sum_le_exp_of_nonneg hr d) (by positivity) (by positivity)

theorem benchmark_cut_exp : Real.exp (-58.05189) ≤ 616 / 10^28 := by
  have he := real_exp_lower 58 (r := 0.05189) (by norm_num) 4
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [show (58.05189:ℝ) = (58:ℕ)+0.05189 by norm_num]
  exact le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial])
    (mul_le_mul_of_nonneg_left he (by norm_num))

theorem benchmark_score_exp : Real.exp (-47.77911) ≤ 17776 / 10^25 := by
  have he := real_exp_lower 47 (r := 0.77911) (by norm_num) 8
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [show (47.77911:ℝ) = (47:ℕ)+0.77911 by norm_num]
  exact le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial])
    (mul_le_mul_of_nonneg_left he (by norm_num))

theorem benchmark_filter_exp : Real.exp (-125) ≤ 517 / 10^57 := by
  have he := real_exp_lower 125 (r := 0) (by norm_num) 1
  rw [add_zero,Nat.cast_ofNat] at he
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left he (by norm_num))

end CVQKD.Discrete
