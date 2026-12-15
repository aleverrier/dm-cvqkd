import CVQKD.Discrete.Protocol.JointFilter
import Mathlib.Topology.MetricSpace.Contracting

/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
namespace CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal

open MeasureTheory Filter
open scoped Topology

open CVQKD.Heterodyne
open scoped ENNReal


theorem ratio_power {s t x : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (t / (s+t))^2 ≤ (t/s)^x := by
  rcases le_total (t/s) 1 with h|h
  · have hm := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ht hs.le) h hx hx'
    rw [Real.rpow_two] at hm
    exact (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left ht hs (le_add_of_nonneg_right ht)) 2).trans hm
  · exact (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))).trans
      (Real.one_le_rpow h hx)

variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem joint_entry (u : H) (v : G) {s t : ℝ}
    (hu : S u = (s:ℂ) • u) (hv : adjoint A (A v) = (t:ℂ) • v) :
    ((s+t:ℝ):ℂ) * inner ℂ u (jointAmplitude hS A v) = (s:ℂ) * inner ℂ u (A v) := by
  let V := jointAdjoint hS A
  have he := congrArg (fun w : G => inner ℂ w v) (joint_equation hS A u)
  have hy : inner ℂ (A (V u)) (A v) = (t:ℂ) * inner ℂ (V u) v := by
    rw [← adjoint_inner_right,hv,inner_smul_right]
  change inner ℂ (V (S u)) v = inner ℂ (adjoint A (S u - A (V u))) v at he
  rw [hu,map_smul,inner_smul_left,Complex.conj_ofReal,adjoint_inner_left,inner_sub_left,
    inner_smul_left,Complex.conj_ofReal,hy] at he
  change _ * inner ℂ u (adjoint V v) = _
  rw [adjoint_inner_right,Complex.ofReal_add]
  linear_combination he

theorem joint_zero (u : H) (hu : S u = 0) : jointAdjoint hS A u = 0 := by
  have h := joint_quarter_form hS A u
  rw [hu,inner_zero_left,Complex.zero_re] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (jointAdjoint hS A u)])

theorem joint_entry_error (u : H) (v : G) {s t x : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : S u = (s:ℂ) • u) (hv : adjoint A (A v) = (t:ℂ) • v)
    (hsupp : s = 0 → inner ℂ u (A v) = 0) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    ‖inner ℂ u ((jointAmplitude hS A - A) v)‖^2 ≤
      (t/s)^x * ‖inner ℂ u (A v)‖^2 := by
  rw [sub_apply,inner_sub_right]
  rcases hs.eq_or_lt with hz|hp
  · have h0 := joint_zero hS A u (by simpa [← hz] using hu)
    rw [jointAmplitude,adjoint_inner_right,h0,inner_zero_left,hsupp hz.symm]
    simp
  have he := joint_entry hS A u v hu hv
  have hf : inner ℂ u (jointAmplitude hS A v) - inner ℂ u (A v) =
      -((t / (s+t) : ℝ):ℂ) * inner ℂ u (A v) := by
    have hpos : ((s+t:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show s+t ≠ 0 by positivity)
    apply mul_left_cancel₀ hpos
    rw [mul_sub,he,← mul_assoc,Complex.ofReal_div,mul_neg,
      mul_div_cancel₀ _ hpos,Complex.ofReal_add]
    ring
  rw [hf,norm_mul,mul_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (ratio_power hp ht hx hx') (sq_nonneg _)


/-- Squared Hilbert-Schmidt error. The extended sum is meaningful even
when the weighted spectral moment diverges. No finiteness of either
eigenbasis is required. A finite right-hand side proves summability. -/
theorem joint_disturbance {I J : Type*} (u : HilbertBasis I ℂ H) (v : HilbertBasis J ℂ G)
    (s : I → ℝ) (t : J → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ j, 0 ≤ t j)
    (hu : ∀ i, S (u i) = (s i:ℂ) • u i)
    (hv : ∀ j, adjoint A (A (v j)) = (t j:ℂ) • v j)
    (hsupp : ∀ i, s i = 0 → ∀ j, inner ℂ (u i) (A (v j)) = 0)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (∑' j, ENNReal.ofReal (‖(jointAmplitude hS A - A) (v j)‖^2)) ≤
      ∑' j, ∑' i, ENNReal.ofReal ((t j/s i)^x * ‖inner ℂ (u i) (A (v j))‖^2) := by
  apply ENNReal.tsum_le_tsum
  intro j
  rw [hilbertBasis_norm_sq_ofReal u]
  exact ENNReal.tsum_le_tsum (fun i => ENNReal.ofReal_le_ofReal
    (joint_entry_error hS A _ _ (hs i) (ht j) (hu i) (hv j) (fun h => hsupp i h j) hx hx'))

end CVQKD.Discrete
