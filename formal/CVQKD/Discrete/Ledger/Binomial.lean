import CVQKD.Discrete.Refined.Security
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

theorem beta_markov_sum (N K : ℕ) (hKN : K ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (∑ j ∈ Finset.range (K + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)) ≤
      Real.exp (s*K + N*(p*(s^2/2-s))) := by
  let w (j : ℕ) := (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have he : Real.exp (-s) ≤ 1 - s + s^2/2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h : 0 ≤ 1 - s + s^2/2 := by nlinarith [sq_nonneg (s-1)]
    nlinarith only [mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hs) h,
      sq_nonneg (s^2)]
  have hu : p * Real.exp (-s) + (1 - p) ≤ Real.exp (p*(s^2/2-s)) := by
    nlinarith [Real.add_one_le_exp (p*(s^2/2-s)), mul_le_mul_of_nonneg_left he hp0]
  rw [Real.exp_add,Real.exp_nat_mul,← div_le_iff₀' (Real.exp_pos _),div_eq_inv_mul,
    ← Real.exp_neg]
  calc
    _ ≤ ∑ j ∈ Finset.range (K + 1), (Real.exp (-s)) ^ j * w j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hjK : j ≤ K := by simpa using (Finset.mem_range.mp hj)
      apply mul_le_mul_of_nonneg_right _ (hw j)
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hjK) hs]
    _ ≤ ∑ j ∈ Finset.range (N + 1), (Real.exp (-s)) ^ j * w j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro j _ _
      positivity
    _ = (p * Real.exp (-s) + (1 - p)) ^ N := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [w]
      rw [mul_pow]
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hu _

theorem beta_markov (hn : 4 ≤ n) (K : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) :
    1 - CVQKD.Gaussian.regularizedBeta n K η ≤
      Real.exp (s*K + ((n+K-3 : ℕ):ℝ)*(η*(s^2/2-s))) := by
  rw [← CVQKD.Gaussian.betaSurvival_eq_one_sub_regularizedBeta hn,
    CVQKD.Gaussian.betaSurvival_eq_binomial_sum hn]
  exact beta_markov_sum _ _ (by omega) h0 h1 s hs

end CVQKD.Discrete
