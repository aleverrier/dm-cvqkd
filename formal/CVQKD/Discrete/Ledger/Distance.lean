import CVQKD.Discrete.Ledger.Exponents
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

variable {K : ℕ} {η u b : ℝ}

def revisedTail (b : ℝ) := (2:ℝ)^19 * Real.exp (-(125+b))

theorem benchmark_radial_error (hK : 123163948 ≤ K) (hK' : K ≤ 123182827)
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) (hu : 47.77911 ≤ u)
    {L : Levels m →L[ℂ] Levels m} (hL : frameConstant 100000000 L ≤ Real.exp b) :
    Real.sqrt (radialError 100000000 K 600000 η u 124 (revisedTail b) L) ≤
      42268 / 10^15 := by
  have he := benchmark_cutoff hK hK' hη hη'
  obtain ⟨_,ht,hc⟩ := benchmark_budget hK hK' hη hη'
  have hf : frameConstant 100000000 L * revisedTail b ≤ 2^19 * (517 / 10^57) := by
    unfold revisedTail
    refine (mul_le_mul_of_nonneg_right hL (by positivity)).trans ?_
    rw [mul_left_comm,← Real.exp_add,show b + -(125+b) = -125 by ring]
    exact mul_le_mul_of_nonneg_left benchmark_filter_exp (by positivity)
  have hv : Real.exp (-124) ≤ 3 * (517 / 10^57) := by
    rw [show (-124:ℝ) = 1 + (-125) by norm_num,Real.exp_add]
    exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) benchmark_filter_exp
      (Real.exp_pos _).le (by norm_num)
  have hs := (Real.exp_le_exp.mpr (neg_le_neg hu)).trans benchmark_score_exp
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  have hl := mul_le_mul_of_nonneg_left hf ht.le
  have hh := hl.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  unfold radialError
  have hw := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ (17776:ℝ)/10^25 + 3 * (517/10^57))
    (by norm_num : (0:ℝ) < 1 - 1 / 10^14) (sub_le_sub_left he 1)
  refine le_trans (add_le_add ((div_le_div_of_nonneg_right
    (add_le_add hs hv) (by linarith)).trans hw) hh) ?_
  norm_num

def ledgerPA : ℝ := 1 / 1280000000000

theorem benchmark_distance {C : Constellation m} {M : Mixing m}
    (P : Tests 100000000 m C M)
    (hK : 123163948 ≤ K) (hK' : K ≤ 123182827)
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) (hu : 47.77911 ≤ u)
    (hL : frameConstant 100000000 (samplingMap C M) ≤ Real.exp b)
    (hq : P.q K ≤ Real.exp (-58.05189)) :
    ((2:ℝ)^36)⁻¹ + P.radialLoss K 600000 η u 124 (revisedTail b) + ledgerPA/2 ≤
      1 / 10^10 := by
  have hw : Real.sqrt (P.q K) ≤ 249 / 10^15 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,(hq.trans benchmark_cut_exp).trans (by norm_num)⟩
  have hh := benchmark_radial_error hK hK' hη hη' hu hL
  unfold Tests.radialLoss ledgerPA
  linarith only [hw,hh]

end CVQKD.Discrete
