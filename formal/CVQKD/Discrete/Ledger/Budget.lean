import CVQKD.Discrete.Ledger.Cutoff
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

theorem benchmark_volume (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) :
    normalizingMass 100000000 η ≤ 1985 * 10^28 := by
  have hp : 0 < η := by linarith
  have hh : η / (1 - η) ≤ 0.55394 / (1 - 0.55394) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  unfold normalizingMass CVQKD.Gaussian.aN
  norm_num only [Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg hp.le (by linarith)) hh 4) (by norm_num)).trans (by norm_num)

theorem benchmark_budget (hK : 123163948 ≤ K) (hK' : K ≤ 123182827)
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) :
    errorBound 100000000 (K+600000-1) η < 1 ∧
    0 < radialBudget 100000000 K 600000 η ∧
    radialBudget 100000000 K 600000 η ≤ 331 * 10^23 := by
  have he := benchmark_cutoff hK hK' hη hη'
  have ht := normalizingMass_pos 100000000 (by norm_num) (by linarith : 0 < η) (by linarith)
  have he' : 0 < 1 - errorBound 100000000 (K+600000-1) η := by linarith
  unfold radialBudget
  refine ⟨by linarith, by positivity, ?_⟩
  rw [← mul_div_assoc,mul_one]
  rw [div_le_iff₀ (by positivity),Nat.cast_ofNat]
  linarith only [benchmark_volume hη hη',he]

end CVQKD.Discrete
