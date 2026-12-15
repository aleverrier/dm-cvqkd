import CVQKD.Discrete.Protocol.Smoothing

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

theorem scalar_step {c M δ : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hi : ∀ t : ℝ, 0 < t → (1+2*δ*t)*c ≤ c + t^2*M) : c = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne hc (Ne.symm hn)
  let t := δ*c/(M+1)
  have ht : 0 < t := by unfold t; positivity
  have he : t*(M+1) = δ*c := div_mul_cancel₀ _ (by positivity)
  have hx : t*M < 2*δ*c := by nlinarith
  nlinarith only [mul_lt_mul_of_pos_left hx ht, hi t ht]

theorem drift_bound (S : H →L[ℂ] H) (hS : S.IsPositive) (t : ℝ) (ht : 0 < t) (x : H) :
    ‖x - (t:ℂ) • S x‖^2 ≤ (1+t^2*‖S‖^2) * ‖x‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht]
  have hn : 0 ≤ (inner ℂ x (S x)).re := hS.re_inner_nonneg_right x
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  have hl := pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm x) 2
  nlinarith only [mul_nonneg ht.le hn,mul_le_mul_of_nonneg_left hl (sq_nonneg t)]

/-- A positive first-order increase in a putative positive Rayleigh
quotient is impossible if its squared norm grows only quadratically. -/
theorem variational_nonpositive (S : H →L[ℂ] H) (hS : S.IsPositive)
    (f : H → ℝ) {δ B M : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : ∀ x, f x ≤ B * ‖x‖^2)
    (hd : ∀ x (t : ℝ), 0 < t → (1+2*δ*t) * f x ≤
      f (x - (t:ℂ) • S x) + t^2 * M * ‖x‖^2) (x : H) : f x ≤ 0 := by
  let bounds := {c : ℝ | 0 ≤ c ∧ ∀ z, f z ≤ c * ‖z‖^2}
  let c := sInf bounds
  have hne : bounds.Nonempty := ⟨B,hB,hb⟩
  have hc : 0 ≤ c := le_csInf hne fun _ h => h.1
  have hbest (z : H) : f z ≤ c * ‖z‖^2 := by
    by_cases hz : z = 0
    · simpa [hz] using hb z
    have hu : 0 < ‖z‖ ^ 2 := by positivity
    apply (div_le_iff₀ hu).mp
    exact le_csInf hne (fun _ h => (div_le_iff₀ hu).mpr (h.2 z))
  have he : c = 0 := by
    apply scalar_step hc (show 0 ≤ c*‖S‖^2 + M by positivity) hδ
    intro t ht
    have hpos : 0 < 1+2*δ*t := by positivity
    rw [mul_comm _ c,← le_div_iff₀ hpos]
    refine csInf_le (show BddBelow bounds from ⟨0,fun _ h => h.1⟩) ⟨by positivity,?_⟩
    intro z
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos,mul_comm (f z)]
    refine (hd z t ht).trans ?_
    have h := (hbest _).trans (mul_le_mul_of_nonneg_left (drift_bound S hS t ht z) hc)
    exact (add_le_add_left h _).trans_eq (by ring)
  simpa [he] using hbest x

end CVQKD.Discrete
