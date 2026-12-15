import CVQKD.Discrete.Ledger.Budget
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

theorem log_credit {x : ℝ} (hx : 0 < x) (j : ℕ) (hj : x ≤ 2^j) :
    Real.logb 2 x ≤ (j:ℝ) := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) hx,Real.rpow_natCast]
  exact hj

theorem sampler_credit {x b c : ℝ} (hx : 0 < x) (hb : x ≤ Real.exp b)
    (hc : 0 ≤ c) (h : b ≤ c * 0.6931471803) : Real.logb 2 x ≤ c := by
  have he := Real.log_le_log hx hb
  rw [Real.log_exp] at he
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
  exact he.trans (h.trans (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hc))

def revisedThreshold (w x : ℝ) : ℝ := (2:ℝ) ^ (w - 19 / x)

theorem benchmark_factor {K : ℕ} {η b c : ℝ} (w x : ℝ)
    (hK : 123163948 ≤ K) (hK' : K ≤ 123182827)
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) (hc : 0 ≤ c)
    (h : b ≤ c * 0.6931471803) {L : Levels m →L[ℂ] Levels m}
    (hL : frameConstant 100000000 L ≤ Real.exp b) (hL' : L ≠ 0) :
    Real.logb 2 (radialFactor 100000000 K 600000 η (revisedThreshold w x) L) ≤
      85 + (c + (w - 19 / x - 2)) := by
  have ⟨_,hp,hu⟩ := benchmark_budget hK hK' hη hη'
  have hf : 0 < frameConstant 100000000 L := by
    have := norm_pos_iff.mpr hL'
    unfold frameConstant
    positivity
  have hr : 0 < revisedThreshold w x := by unfold revisedThreshold; positivity
  have hb : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num,Real.logb_rpow (by norm_num) (by norm_num)]
  rw [radialFactor,filterConstant,Real.logb_mul hp.ne' (by positivity),
    Real.logb_mul hf.ne' (by positivity),Real.logb_div hr.ne' (by norm_num),hb,
    revisedThreshold,Real.logb_rpow (by norm_num) (by norm_num)]
  exact add_le_add (by simpa using log_credit hp 85 (hu.trans (by norm_num)))
    (add_le_add (sampler_credit hf hL hc h) le_rfl)

end CVQKD.Discrete
