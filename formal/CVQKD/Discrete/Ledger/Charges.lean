import CVQKD.Discrete.Ledger.Sampler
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

variable {C : Constellation m} {M : Mixing m} (P : Tests 100000000 m C M)

theorem Tests.three_energy (hr : 0.0003072360900989 ≤ P.r) (ht : P.r ≤ 0.0003072360900990)
    (hs : P.energy.τ ≤ 3.228058503592) (hc : P.energy.cost ≤ 36.7196) :
    P.q 123163948 ≤ Real.exp (-58.05189) := by
  refine P.energy_bound (by norm_num) hr ht hs (by norm_num) hc ?_
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by norm_num : |(-0.0003072360900989:ℝ)| < 1) 4)).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

theorem Tests.seven_energy (hr : 0.0003036002130954 ≤ P.r) (ht : P.r ≤ 0.0003036002130955)
    (hs : P.energy.τ ≤ 3.228684907327) (hc : P.energy.cost ≤ 22.4896) :
    P.q 123182827 ≤ Real.exp (-58.05189) := by
  refine P.energy_bound (by norm_num) hr ht hs (by norm_num) hc ?_
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by norm_num : |(-0.0003036002130954:ℝ)| < 1) 4)).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

end CVQKD.Discrete
