import CVQKD.Discrete.FockColumns
import CVQKD.Components.ComplexGaussianIntegral
import CVQKD.Operator.PositiveMixture

/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

def logTilt (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) : ℝ :=
  -(d - 1) * ‖x‖ ^ 2 + 2 * (conj x * w).re - g

def tiltDensity (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) : ℝ :=
  Real.exp (logTilt d w g x) / Real.pi

theorem tiltDensity_pos (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) : 0 < tiltDensity d w g x :=
  div_pos (Real.exp_pos _) Real.pi_pos

def tiltKet (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) : Mode :=
  (Real.sqrt (tiltDensity d w g x) : ℂ) • oneModeCoherent x

theorem continuous_tiltKet (d : ℝ) (w : ℂ) (g : ℝ) : Continuous (tiltKet d w g) := by
  have ha : Continuous oneModeAmplitude :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun _ => continuous_id))
  have hk : Continuous oneModeCoherent := continuous_opticalCoherent.comp ha
  unfold tiltKet tiltDensity logTilt
  fun_prop

theorem norm_tiltKet_sq (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) :
    ‖tiltKet d w g x‖ ^ 2 = tiltDensity d w g x := by
  rw [tiltKet, norm_smul, oneModeCoherent, opticalCoherent_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (tiltDensity_pos _ _ _ _).le]

theorem integrable_tiltRank {d : ℝ} (hd : 1 < d) (w : ℂ) (g : ℝ) :
    Integrable (fun x => rankOne ℂ (tiltKet d w g x) (tiltKet d w g x)) := by
  have hi : Integrable (tiltDensity d w g) := by
    unfold tiltDensity logTilt
    simpa only [Real.exp_sub] using
      ((integrable_realGaussian (sub_pos.mpr hd) w).div_const (Real.exp g)).div_const Real.pi
  apply hi.mono' (Operator.aestronglyMeasurable_rankOne
    (continuous_tiltKet d w g).aestronglyMeasurable)
  filter_upwards with x
  simp only [norm_rankOne, ← sq, norm_tiltKet_sq, le_refl]

/-- Include the constant weight by the weak resolution of the identity.
At the boundary d = 1, nonzero linear shifts are excluded. -/
def ValidTilt (d : ℝ) (w : ℂ) : Prop := 1 < d ∨ (d = 1 ∧ w = 0)

theorem ValidTilt.pos {d : ℝ} {w : ℂ} (hd : ValidTilt d w) : 0 < d := by
  rcases hd with h | ⟨rfl, _⟩
  · exact lt_trans zero_lt_one h
  · exact zero_lt_one

theorem weak_resolution (u v : Mode) :
    inner ℂ u v = (Real.pi : ℂ)⁻¹ * ∫ x : ℂ,
      inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v := by
  have he := integral_opticalAmplitude_inner u v
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Fintype.card_fin, pow_one, Complex.real_smul, Complex.ofReal_inv] at he
  rw [← he, ← oneCopyAliceCoordinates_measurePreserving.integral_comp
    oneCopyAliceCoordinates.measurableEmbedding (fun x => inner ℂ u (oneModeCoherent x) *
      inner ℂ (oneModeCoherent x) v)]
  simp only [oneCopyAliceCoordinates_apply, oneModeCoherent, oneModeAmplitude_eq,
    opticalAmplitude, inner_conj_symm]

def tiltEffect (d : ℝ) (w : ℂ) (g : ℝ) : Mode →L[ℂ] Mode :=
  if d = 1 ∧ w = 0 then (Real.exp (-g) : ℂ) • ContinuousLinearMap.id ℂ Mode
  else ∫ x, rankOne ℂ (tiltKet d w g x) (tiltKet d w g x)

theorem tiltEffect_positive {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (tiltEffect d w g).IsPositive := by
  rcases hd with h | ⟨rfl, rfl⟩
  · rw [tiltEffect, if_neg (fun hw => h.ne' hw.1)]
    exact Operator.isPositive_rankOne_integral (integrable_tiltRank h w g)
  · rw [tiltEffect, if_pos ⟨rfl, rfl⟩]
    exact ContinuousLinearMap.isPositive_id.smul_of_nonneg
      (Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le, rfl⟩)

theorem tiltEffect_inner {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (u v : Mode) :
    inner ℂ u (tiltEffect d w g v) = ∫ x : ℂ, (tiltDensity d w g x : ℂ) *
      inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v := by
  rcases hd with h | ⟨rfl, rfl⟩
  · rw [tiltEffect, if_neg (fun hw => h.ne' hw.1), Operator.inner_rankOne_integral (integrable_tiltRank h w g)]
    apply integral_congr_ae
    filter_upwards with x
    rw [tiltKet, inner_smul_right, inner_smul_left, Complex.conj_ofReal, mul_mul_mul_comm,
      ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (tiltDensity_pos _ _ _ _).le, mul_assoc]
  · rw [tiltEffect, if_pos ⟨rfl, rfl⟩, _root_.smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right, weak_resolution u v]
    have hc (x : ℂ) : tiltDensity 1 0 g x = Real.exp (-g) / Real.pi := by
      simp [tiltDensity, logTilt]
    simp_rw [hc, Complex.ofReal_div, mul_assoc]
    rw [integral_const_mul, div_eq_mul_inv, mul_assoc]

theorem tilt_integrand (d : ℝ) (w : ℂ) (g : ℝ) (z t x : ℂ) :
    (tiltDensity d w g x : ℂ) * bargmann z (oneModeCoherent x) *
      inner ℂ (oneModeCoherent x) (oneModeCoherent t) =
    (Complex.exp (-(g : ℂ) - (‖t‖ : ℂ) ^ 2 / 2) / Real.pi) *
      Complex.exp (-(d : ℂ) * (‖x‖ : ℂ) ^ 2 + (z + conj w) * x + (t + w) * conj x) := by
  rw [bargmann_coherent, oneModeCoherent_inner, tiltDensity, logTilt,
    Complex.ofReal_div, Complex.ofReal_exp, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have hc := Complex.add_conj (conj x * w)
  simp only [map_mul, starRingEnd_self_apply] at hc
  push_cast at hc ⊢
  rw [← hc]
  ring_nf

theorem bargmann_tilt_coherent {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z t : ℂ) :
    bargmann z (tiltEffect d w g (oneModeCoherent t)) =
      Complex.exp (-(g : ℂ) + ((z + conj w) / d) * w) / d *
        bargmann ((z + conj w) / d) (oneModeCoherent t) := by
  rw [bargmann_apply, tiltEffect_inner hd, ← integral_const_mul]
  have h (x : ℂ) : (Real.exp (‖z‖ ^ 2 / 2) : ℂ) *
      ((tiltDensity d w g x : ℂ) * inner ℂ (oneModeCoherent (conj z)) (oneModeCoherent x) *
        inner ℂ (oneModeCoherent x) (oneModeCoherent t)) =
      (tiltDensity d w g x : ℂ) * bargmann z (oneModeCoherent x) *
        inner ℂ (oneModeCoherent x) (oneModeCoherent t) := by rw [bargmann_apply]; ring
  simp_rw [h, tilt_integrand]
  rw [integral_const_mul, integral_complexGaussian hd.pos, bargmann_coherent]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd' := Complex.ofReal_ne_zero.mpr hd.pos.ne'
  field_simp
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- Composition formula for every input vector, including the inverse columns. -/
theorem bargmann_tilt {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z : ℂ) (v : Mode) :
    bargmann z (tiltEffect d w g v) =
      Complex.exp (-(g : ℂ) + ((z + conj w) / d) * w) / d *
        bargmann ((z + conj w) / d) v := by
  apply oneModeCoherentCombination_denseRange.induction_on (p := fun v =>
    bargmann z (tiltEffect d w g v) =
      Complex.exp (-(g : ℂ) + ((z + conj w) / d) * w) / d *
        bargmann ((z + conj w) / d) v) v
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  intro p
  simp only [oneModeCoherentCombination, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [bargmann_tilt_coherent hd]
  ring

theorem tiltEffect_injective {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    Function.Injective (tiltEffect d w g) := by
  intro u v huv
  apply bargmann_ext
  intro z
  have hd' := Complex.ofReal_ne_zero.mpr hd.pos.ne'
  have he := congrArg (bargmann ((d : ℂ) * z - conj w)) huv
  rw [bargmann_tilt hd, bargmann_tilt hd, sub_add_cancel, mul_div_cancel_left₀ _ hd'] at he
  exact mul_left_cancel₀ (div_ne_zero (Complex.exp_ne_zero _) hd') he

end CVQKD.Discrete
