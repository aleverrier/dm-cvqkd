import CVQKD.Components.ComplexGaussianIntegral

/-!
# Exact positive two-mode Gaussian integral

This scalar result uses ordinary complex Lebesgue volume on both coordinates.
Global integrability is proved from the integrable norm of the sections before
Fubini is used. The two independent displacements need not be nonzero.
-/

noncomputable section
open scoped ComplexConjugate
open MeasureTheory

namespace CVQKD.Components

/-- The positive scalar kernel for two coupled complex amplitudes. -/
def twoModeGaussian (a b h z w : ℂ) : ℝ :=
  Real.exp (-‖z‖ ^ 2 - ‖w‖ ^ 2 +
    2 * (a * conj z + b * conj w + h * conj z * conj w).re)

private theorem twoModeGaussian_split_right (a b h z w : ℂ) :
    twoModeGaussian a b h z w =
      Real.exp (-‖z‖ ^ 2 + 2 * (a * conj z).re) *
        Real.exp (-‖w‖ ^ 2 + 2 * (conj w * (b + h * conj z)).re) := by
  rw [twoModeGaussian, ← Real.exp_add]
  congr 1
  simp only [Complex.add_re, mul_add]
  simp only [Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem twoModeGaussian_complete_square (a b h z : ℂ) :
    -‖z‖ ^ 2 + 2 * (a * conj z).re + ‖b + h * conj z‖ ^ 2 =
      ‖b‖ ^ 2 + (-(1 - ‖h‖ ^ 2) * ‖z‖ ^ 2 +
        2 * (conj z * (a + h * conj b)).re) := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_conj]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem integrable_twoModeGaussian_right (a b h z : ℂ) :
    Integrable (twoModeGaussian a b h z) := by
  change Integrable (fun w : ℂ => twoModeGaussian a b h z w)
  have hi := (integrable_realGaussian (s := 1) (by norm_num) (b + h * conj z)).const_mul
    (Real.exp (-‖z‖ ^ 2 + 2 * (a * conj z).re))
  simpa only [neg_one_mul, twoModeGaussian_split_right] using hi

private theorem integral_twoModeGaussian_right (a b h z : ℂ) :
    (∫ w : ℂ, twoModeGaussian a b h z w) =
      (Real.pi * Real.exp (‖b‖ ^ 2)) *
        Real.exp (-(1 - ‖h‖ ^ 2) * ‖z‖ ^ 2 +
          2 * (conj z * (a + h * conj b)).re) := by
  simp_rw [twoModeGaussian_split_right]
  rw [integral_const_mul]
  have hi := integral_realGaussian (s := 1) (by norm_num) (b + h * conj z)
  simp only [neg_one_mul, div_one] at hi
  rw [hi]
  calc
    _ = Real.pi * Real.exp (-‖z‖ ^ 2 + 2 * (a * conj z).re +
        ‖b + h * conj z‖ ^ 2) := by simp only [Real.exp_add]; ring
    _ = _ := by
      rw [twoModeGaussian_complete_square, Real.exp_add]
      ring

private theorem integrable_integral_twoModeGaussian (a b : ℂ) {h : ℂ}
    (hh : ‖h‖ ^ 2 < 1) :
    Integrable (fun z : ℂ => ∫ w : ℂ, twoModeGaussian a b h z w) := by
  simp_rw [integral_twoModeGaussian_right]
  exact (integrable_realGaussian (sub_pos.mpr hh) (a + h * conj b)).const_mul
    (Real.pi * Real.exp (‖b‖ ^ 2))

/-- Absolute integrability over the full pair of complex coordinates. This is
established by the norm-section criterion, without presupposing Fubini. -/
theorem integrable_twoModeGaussian (a b : ℂ) {h : ℂ} (hh : ‖h‖ ^ 2 < 1) :
    Integrable (fun p : ℂ × ℂ => twoModeGaussian a b h p.1 p.2) := by
  rw [Measure.volume_eq_prod]
  have hc : Continuous (fun p : ℂ × ℂ => twoModeGaussian a b h p.1 p.2) := by
    unfold twoModeGaussian
    fun_prop
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (integrable_twoModeGaussian_right a b h), ?_⟩
  have hn (z w : ℂ) : ‖twoModeGaussian a b h z w‖ = twoModeGaussian a b h z w :=
    Real.norm_of_nonneg (Real.exp_nonneg _)
  simp_rw [hn]
  exact integrable_integral_twoModeGaussian a b hh

/-- The exact sequential integral, with the `w` coordinate integrated first. -/
theorem integral_integral_twoModeGaussian (a b : ℂ) {h : ℂ} (hh : ‖h‖ ^ 2 < 1) :
    (∫ z : ℂ, ∫ w : ℂ, twoModeGaussian a b h z w) =
      Real.pi ^ 2 / (1 - ‖h‖ ^ 2) *
        Real.exp (‖b‖ ^ 2 + ‖a + h * conj b‖ ^ 2 / (1 - ‖h‖ ^ 2)) := by
  simp_rw [integral_twoModeGaussian_right]
  rw [integral_const_mul, integral_realGaussian (sub_pos.mpr hh), Real.exp_add]
  ring

/-- The exact full-plane-pair integral with ordinary product Lebesgue volume. -/
theorem integral_twoModeGaussian (a b : ℂ) {h : ℂ} (hh : ‖h‖ ^ 2 < 1) :
    (∫ p : ℂ × ℂ, twoModeGaussian a b h p.1 p.2) =
      Real.pi ^ 2 / (1 - ‖h‖ ^ 2) *
        Real.exp (‖b‖ ^ 2 + ‖a + h * conj b‖ ^ 2 / (1 - ‖h‖ ^ 2)) := by
  rw [Measure.volume_eq_prod]
  rw [integral_prod _ (by
    simpa only [Measure.volume_eq_prod] using integrable_twoModeGaussian a b hh)]
  exact integral_integral_twoModeGaussian a b hh

end CVQKD.Components
