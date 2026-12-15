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

variable {K : ℕ} {η : ℝ}

theorem benchmark_exponent {L : ℕ} (hK : 123763947 ≤ L) (hK' : L ≤ 123782826)
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) :
    1 - CVQKD.Gaussian.regularizedBeta 100000000 L η ≤ 1 / 10^40 := by
  have hh := beta_markov (n := 100000000) (by norm_num) L
    (by linarith : 0 ≤ η) (by linarith) 0.0014 (by norm_num)
  refine hh.trans (le_trans (b := Real.exp (-100)) ?_ ?_)
  · rw [Real.exp_le_exp]
    have hL : (L:ℝ) ≤ 123782826 := by exact_mod_cast hK'
    have hN : (223763944:ℝ) ≤ ((100000000+L-3:ℕ):ℝ) := by
      exact_mod_cast (by omega : 223763944 ≤ 100000000+L-3)
    have h := mul_le_mul hN hη (by norm_num) (by positivity)
    linarith only [h,hL]
  · have he : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hh := pow_le_pow_left₀ (by norm_num) he 100
    rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at hh
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (10:ℝ)^40 ≤ 2.7^100).trans hh)

theorem benchmark_prefactor {L : ℕ} (hK : L ≤ 123782826) :
    0 ≤ CVQKD.Gaussian.Bnk 100000000 L ∧ CVQKD.Gaussian.Bnk 100000000 L ≤ 10^26 := by
  have he : (L:ℝ) ≤ 123782826 := by exact_mod_cast hK
  unfold CVQKD.Gaussian.Bnk
  norm_num only [Nat.cast_ofNat]
  constructor
  · positivity
  · have hx : (100000000:ℝ)+L-1 ≤ 223782825 := by linarith
    have hy : (100000000:ℝ)+L-2 ≤ 223782824 := by linarith
    have hh : (L:ℝ)+1 ≤ 123782827 := by linarith
    have hl := Nat.cast_nonneg (α := ℝ) L
    refine le_trans (b := (123782827 * 223782825^2 * 223782824^2 /
        ((100000000-1)*(100000000-3)) : ℝ)) ?_ (by norm_num)
    gcongr <;> linarith

theorem benchmark_cutoff (hK : 123163948 ≤ K) (hK' : K ≤ 123182827)
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) :
    errorBound 100000000 (K+600000-1) η ≤ 1 / 10^14 := by
  have ⟨hl,hu⟩ := benchmark_prefactor (L := K+600000-1) (by omega)
  have he := benchmark_exponent (L := K+600000-1) (by omega) (by omega) hη hη'
  exact (mul_le_mul_of_nonneg_left he hl).trans
    ((mul_le_mul_of_nonneg_right hu (by norm_num)).trans_eq (by norm_num))

end CVQKD.Discrete
