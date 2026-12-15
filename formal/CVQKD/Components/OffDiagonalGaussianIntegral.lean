import CVQKD.Components.TwoModeGaussianIntegral

/-! The sufficient-domain off-diagonal two-mode complex Gaussian integral.
Absolute integrability is proved from the existing positive Gaussian majorant
before Fubini. No conjugacy of the four sources, or nonzero ratio, is required. -/
noncomputable section
open scoped ComplexConjugate
open MeasureTheory
namespace CVQKD.Components

def twoModeGaussianOffDiagonal (q : ℝ) (h u₁ u₂ v₁ v₂ z w : ℂ) : ℂ :=
  Complex.exp (-(‖z‖ : ℂ) ^ 2 - (‖w‖ : ℂ) ^ 2 +
    (q : ℂ) * conj h * z * w + h * conj z * conj w +
    u₁ * z + u₂ * w + v₁ * conj z + v₂ * conj w)

theorem twoModeGaussianOffDiagonal_norm (q : ℝ) (h u₁ u₂ v₁ v₂ z w : ℂ) :
    ‖twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ z w‖ =
      twoModeGaussian ((conj u₁ + v₁) / 2) ((conj u₂ + v₂) / 2)
        (((1 + q) / 2 : ℝ) * h) z w := by
  rw [twoModeGaussianOffDiagonal, Complex.norm_exp, twoModeGaussian]
  congr 1
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_im]
  ring

theorem integrable_twoModeGaussian_offDiagonal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {h : ℂ} (hh : ‖h‖ < 1) (u₁ u₂ v₁ v₂ : ℂ) :
    Integrable (fun p : ℂ × ℂ => twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ p.1 p.2) := by
  have hc : ‖(((1 + q) / 2 : ℝ) : ℂ) * h‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg h) (by linarith)).trans_lt hh
  have hc2 : ‖(((1 + q) / 2 : ℝ) : ℂ) * h‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg ((((1 + q) / 2 : ℝ) : ℂ) * h)]
  apply (integrable_twoModeGaussian ((conj u₁ + v₁) / 2) ((conj u₂ + v₂) / 2) hc2).mono'
  · have hcont : Continuous (fun p : ℂ × ℂ =>
        twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ p.1 p.2) := by
      unfold twoModeGaussianOffDiagonal
      fun_prop
    exact hcont.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p =>
      (twoModeGaussianOffDiagonal_norm q h u₁ u₂ v₁ v₂ p.1 p.2).le

private theorem twoModeGaussianOffDiagonal_split_right (q : ℝ) (h u₁ u₂ v₁ v₂ z w : ℂ) :
    twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ z w =
      Complex.exp (-(‖z‖ : ℂ) ^ 2 + u₁ * z + v₁ * conj z) *
        Complex.exp (-(1 : ℂ) * (‖w‖ : ℂ) ^ 2 +
          (u₂ + (q : ℂ) * conj h * z) * w + (v₂ + h * conj z) * conj w) := by
  rw [twoModeGaussianOffDiagonal, ← Complex.exp_add]
  congr 1
  ring

private theorem offDiagonal_right_exponent (q : ℝ) (h u₁ u₂ v₁ v₂ z : ℂ) :
    -(‖z‖ : ℂ) ^ 2 + u₁ * z + v₁ * conj z +
      (u₂ + (q : ℂ) * conj h * z) * (v₂ + h * conj z) =
    u₂ * v₂ + (-((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 +
      (u₁ + (q : ℂ) * conj h * v₂) * z + (v₁ + h * u₂) * conj z) := by
  simp only [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

private theorem integral_twoModeGaussianOffDiagonal_right
    (q : ℝ) (h u₁ u₂ v₁ v₂ z : ℂ) :
    (∫ w : ℂ, twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ z w) =
      ((Real.pi : ℂ) * Complex.exp (u₂ * v₂)) *
        Complex.exp (-((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 +
          (u₁ + (q : ℂ) * conj h * v₂) * z + (v₁ + h * u₂) * conj z) := by
  simp_rw [twoModeGaussianOffDiagonal_split_right]
  have hi := integral_complexGaussian (s := 1) (by norm_num)
    (u₂ + (q : ℂ) * conj h * z) (v₂ + h * conj z)
  simp only [Complex.ofReal_one, div_one] at hi
  rw [integral_const_mul, hi]
  calc
    _ = (Real.pi : ℂ) * Complex.exp (-(‖z‖ : ℂ) ^ 2 + u₁ * z + v₁ * conj z +
        (u₂ + (q : ℂ) * conj h * z) * (v₂ + h * conj z)) := by
      simp only [Complex.exp_add]
      ring
    _ = _ := by rw [offDiagonal_right_exponent, Complex.exp_add]; ring

private theorem offDiagonal_final_exponent (q : ℝ) (h u₁ u₂ v₁ v₂ : ℂ)
    (hH : (1 - q * ‖h‖ ^ 2 : ℝ) ≠ 0) :
    u₂ * v₂ + (u₁ + (q : ℂ) * conj h * v₂) * (v₁ + h * u₂) /
      ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) =
    (u₁ * v₁ + u₂ * v₂ + h * u₁ * u₂ + (q : ℂ) * conj h * v₁ * v₂) /
      ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) := by
  have hHC : ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  apply (eq_div_iff hHC).mpr
  rw [add_mul, div_mul_cancel₀ _ hHC]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]
  have hh : h * conj h = (‖h‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  linear_combination (q : ℂ) * u₂ * v₂ * hh

/-- Exact off-diagonal Gaussian identity on a sufficient absolute-convergence
domain. The measure is ordinary volume on the two full complex planes. -/
theorem integral_twoModeGaussian_offDiagonal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {h : ℂ} (hh : ‖h‖ < 1) (u₁ u₂ v₁ v₂ : ℂ) :
    (∫ p : ℂ × ℂ, twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ p.1 p.2) =
      ((Real.pi ^ 2 / (1 - q * ‖h‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp ((u₁ * v₁ + u₂ * v₂ + h * u₁ * u₂ +
          (q : ℂ) * conj h * v₁ * v₂) / ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ)) := by
  have hh2 : ‖h‖ ^ 2 < 1 := by nlinarith [norm_nonneg h]
  have hH : 0 < 1 - q * ‖h‖ ^ 2 := by
    have hle := mul_le_of_le_one_left (sq_nonneg ‖h‖) hq1
    linarith
  have hi := integrable_twoModeGaussian_offDiagonal hq0 hq1 hh u₁ u₂ v₁ v₂
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_twoModeGaussianOffDiagonal_right]
  rw [integral_const_mul, integral_complexGaussian hH]
  calc
    _ = ((Real.pi ^ 2 / (1 - q * ‖h‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (u₂ * v₂ + (u₁ + (q : ℂ) * conj h * v₂) * (v₁ + h * u₂) /
          ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.exp_add]
      push_cast
      ring
    _ = _ := by rw [offDiagonal_final_exponent q h u₁ u₂ v₁ v₂ hH.ne']

end CVQKD.Components
