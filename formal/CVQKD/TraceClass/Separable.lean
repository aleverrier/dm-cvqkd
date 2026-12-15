import CVQKD.TraceClass.PositiveBasis
import Mathlib.Topology.Bases

/-! Countability of orthonormal Hilbert coordinates for separable state spaces.
This interface is independent of optical measurement and of trace norms. -/
noncomputable section
open TopologicalSpace
namespace CVQKD.TraceClass
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A Hilbert basis of a separable Hilbert space has countable index. -/
theorem hilbertBasis_countable [SeparableSpace E] {κ : Type*} (b : HilbertBasis κ ℂ E) :
    Countable κ := by
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1 / 2 : ℝ))
      (Metric.ball (b j) (1 / 2 : ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hn : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.norm_eq_one i,
        b.orthonormal.norm_eq_one j, b.orthonormal.inner_eq_zero hij]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun k => ⟨b k, Metric.mem_ball_self (by norm_num)⟩)

end CVQKD.TraceClass
