import CVQKD.Discrete.Synthesis.Row
import CVQKD.Discrete.Synthesis.Integrate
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

variable {K q : ℕ}

theorem tilted_synthesis (hn : 0 < n) {s h a : ℝ} (hs : 0 ≤ s) (ha : a^2 ≤ h)
    (x : Fin K × Fin q → Joint n (CanonicalCopy n)) :
    twoModeForm s h a (∑ i, copyUnit n i.1 i.2 (x i)) ≤
      q * ∑ i, twoModeForm s h a (x i) := by
  let ψ := ∑ i, copyUnit n i.1 i.2 (x i)
  have he (z : Outcome n × Outcome n) : tiltedMass s h a ψ z ≤
      (q:ℝ) * ∑ i, tiltedMass s h a (x i) z := by
    have hu := row_synthesis _ (pairShift_isometry hn) (fun i => recordVector (x i) z)
    have hv : recordVector ψ z =
        ∑ i, matrixUnit (pairShift n) i.1 i.2 (recordVector (x i) z) := by
      simp only [ψ,recordVector,copyUnit,map_sum,eveBra_fiber]
    unfold tiltedMass
    rw [hv,← Finset.mul_sum,mul_left_comm (q:ℝ)]
    exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  have hi := fun i => integrable_tiltedMass hs ha (x i)
  have hu := integral_mono (integrable_tiltedMass hs ha ψ)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul (q:ℝ)) he
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at hu
  unfold twoModeForm
  rw [← Finset.mul_sum,mul_left_comm (q:ℝ)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end CVQKD.Discrete
