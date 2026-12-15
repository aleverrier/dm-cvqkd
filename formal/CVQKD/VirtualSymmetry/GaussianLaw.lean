import CVQKD.VirtualSymmetry.Geometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! The normalized isotropic classical Gaussian law, in ordinary 2n-dimensional
real/imaginary Lebesgue volume. The scale may approach zero without a uniform bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace CVQKD.VirtualSymmetry

/-- The manuscript density `(πs)^(-n) exp(-‖y‖²/s)`. -/
def gaussianDensity (n : ℕ) (s : ℝ) (y : Outcome n) : ℝ :=
  ((Real.pi * s) ^ n)⁻¹ * Real.exp (-‖y‖ ^ 2 / s)

theorem gaussianDensity_eq_zpow (n : ℕ) (s : ℝ) (y : Outcome n) :
    gaussianDensity n s y = (Real.pi * s) ^ (-(n : ℤ)) * Real.exp (-‖y‖ ^ 2 / s) := by
  simp [gaussianDensity]

theorem gaussianDensity_nonneg (n : ℕ) {s : ℝ} (hs : 0 < s) (y : Outcome n) :
    0 ≤ gaussianDensity n s y := by
  unfold gaussianDensity
  positivity

/-- Joint Borel measurability, even with an arbitrary measurable positive scale. -/
theorem measurable_gaussianDensity (n : ℕ) :
    Measurable (fun p : ℝ × Outcome n => gaussianDensity n p.1 p.2) := by
  unfold gaussianDensity
  fun_prop

theorem measurable_gaussianDensity_comp {L : Type*} [MeasurableSpace L]
    (n : ℕ) {s : L → ℝ} (hs : Measurable s) :
    Measurable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2) :=
  (measurable_gaussianDensity n).comp ((hs.comp measurable_fst).prodMk measurable_snd)

theorem integrable_gaussianDensity (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (gaussianDensity n s) volume := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Outcome n) (b := ((s⁻¹ : ℝ) : ℂ)) (by simpa using inv_pos.mpr hs)
    0 (0 : Outcome n)
  have hr := Complex.reCLM.integrable_comp hi
  have hreal : Integrable (fun y : Outcome n => Real.exp (-‖y‖ ^ 2 / s)) volume := by
    convert hr using 1
    ext y
    simp only [Complex.reCLM_apply, zero_mul, add_zero]
    have heq : -((s⁻¹ : ℝ) : ℂ) * (‖y‖ : ℂ) ^ 2 = ((-‖y‖ ^ 2 / s : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact hreal.const_mul _

theorem integral_gaussianDensity (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ y : Outcome n, gaussianDensity n s y ∂volume) = 1 := by
  have hd : Module.finrank ℝ (Outcome n) = 2 * n := by
    rw [finrank_real_of_complex]
    simp [Outcome]
  have hi := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := Outcome n) (b := s⁻¹) (inv_pos.mpr hs)
  have hexp : (∫ y : Outcome n, Real.exp (-‖y‖ ^ 2 / s) ∂volume) = (Real.pi * s) ^ n := by
    convert hi using 1
    · congr 1
      ext y
      congr 1
      ring
    · rw [hd]
      simp
  simp only [gaussianDensity, integral_const_mul]
  rw [hexp, inv_mul_cancel₀]
  exact pow_ne_zero _ (mul_ne_zero Real.pi_ne_zero (ne_of_gt hs))

@[simp] theorem gaussianDensity_outcomeAction (n : ℕ) (s : ℝ)
    (U : CVQKD.Invariant.ModeUnitary n) (y : Outcome n) :
    gaussianDensity n s (outcomeAction n U y) = gaussianDensity n s y := by
  unfold gaussianDensity
  rw [(outcomeAction n U).norm_map]

@[simp] theorem gaussianDensity_outcomeAction_symm (n : ℕ) (s : ℝ)
    (U : CVQKD.Invariant.ModeUnitary n) (y : Outcome n) :
    gaussianDensity n s ((outcomeAction n U).symm y) = gaussianDensity n s y := by
  unfold gaussianDensity
  rw [(outcomeAction n U).symm.norm_map]

section Mixture
variable {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]

/-- Joint integrability follows from fiber normalization, with no lower bound
on the positive, component-dependent Gaussian scale. -/
theorem integrable_gaussianDensity_joint (n : ℕ) {s : L → ℝ}
    (hsm : Measurable s) (hs : ∀ᵐ l ∂μ, 0 < s l) :
    Integrable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2) (μ.prod volume) := by
  apply (integrable_prod_iff (measurable_gaussianDensity_comp n hsm).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hs] with l hl
    exact integrable_gaussianDensity n hl
  · have he : (fun l => ∫ y : Outcome n, ‖gaussianDensity n (s l) y‖ ∂volume) =ᵐ[μ]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [hs] with l hl
      simp only [Real.norm_of_nonneg (gaussianDensity_nonneg n hl _)]
      exact integral_gaussianDensity n hl
    exact (integrable_congr he).mpr (integrable_const 1)

theorem integral_gaussianDensity_joint (n : ℕ) {s : L → ℝ}
    (hsm : Measurable s) (hs : ∀ᵐ l ∂μ, 0 < s l) :
    (∫ p : L × Outcome n, gaussianDensity n (s p.1) p.2 ∂μ.prod volume) = 1 := by
  rw [integral_prod _ (integrable_gaussianDensity_joint n hsm hs)]
  calc
    _ = ∫ _l : L, (1 : ℝ) ∂μ := integral_congr_ae (hs.mono (fun _ h => integral_gaussianDensity n h))
    _ = 1 := by simp

theorem integrable_gaussianDensity_mixture (n : ℕ) {s : L → ℝ}
    (hsm : Measurable s) (hs : ∀ᵐ l ∂μ, 0 < s l) :
    Integrable (fun y : Outcome n => ∫ l, gaussianDensity n (s l) y ∂μ) volume :=
  (integrable_gaussianDensity_joint n hsm hs).integral_prod_right

theorem integral_gaussianDensity_mixture (n : ℕ) {s : L → ℝ}
    (hsm : Measurable s) (hs : ∀ᵐ l ∂μ, 0 < s l) :
    (∫ y : Outcome n, ∫ l, gaussianDensity n (s l) y ∂μ ∂volume) = 1 := by
  rw [← integral_prod_symm _ (integrable_gaussianDensity_joint n hsm hs)]
  exact integral_gaussianDensity_joint n hsm hs

end Mixture

end CVQKD.VirtualSymmetry
