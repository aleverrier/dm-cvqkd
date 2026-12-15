import CVQKD.Discrete.Projection.Pair
import CVQKD.Discrete.Projection.Shrink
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

open CVQKD.Energy

variable {x y d : HermitianTC H}

theorem pair_trace (x y d : HermitianTC H) (a b : ℝ) :
    realTrace (pairForm x y d a b) =
    a*b*realTrace d + a*(a-b)*realTrace x + b*(b-a)*realTrace y := by
  simp only [pairForm,map_add,map_smul,smul_eq_mul]

theorem Compatible.mass (h : Compatible x y d) :
    realTrace y ≤ 2 * realTrace x + 2 * realTrace d := by
  have hh := (h 2 1).trace_nonneg
  rw [pair_trace] at hh
  linarith

theorem Compatible.polar (h : Compatible x y d) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * ‖a^2 • x - b^2 • y‖ ≤
      t * (2 * (a^2 * realTrace x + b^2 * realTrace y)) +
        t⁻¹ * realTrace (pairForm x y d a b) := by
  let D := pairForm x y d a b + t^2 • pairForm x y d a (-b)
  let N := a^2 • x - b^2 • y
  have hp : Positive (D + (2*t) • N) := by
    have he : D + (2*t) • N = pairForm x y d (a*(1+t)) (b*(1-t)) := by
      unfold D N pairForm
      module
    rw [he]
    exact h _ _
  have hm : Positive (D - (2*t) • N) := by
    have he : D - (2*t) • N = pairForm x y d (a*(1-t)) (b*(1+t)) := by
      unfold D N pairForm
      module
    rw [he]
    exact h _ _
  have hh := norm_le_trace_of_positive_add_sub hp hm
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*t)] at hh
  have hz : realTrace (pairForm x y d a (-b)) ≤
      2*(a^2*realTrace x + b^2*realTrace y) := by
    have hf := (h a b).trace_nonneg
    rw [pair_trace] at hf ⊢
    linarith
  unfold D at hh
  rw [map_add,map_smul,smul_eq_mul] at hh
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne',one_mul]
  change t * (2 * ‖N‖) ≤ _
  linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg t)]

end CVQKD.Discrete
