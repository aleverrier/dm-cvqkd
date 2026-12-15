import CVQKD.Parallel.SourceReplacement.Vector
import CVQKD.VirtualSymmetry.GaussianLaw
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Exact ordinary-volume record law and its real change of variables to the
manuscript's normalized Gaussian modulation law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open MeasureTheory
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

/-- The sqrt-power coefficient is exactly the manuscript's real n/2 power. -/
theorem conditionalScalar_eq_rpow (n : ℕ) (p : Parameter) (x : Outcome n) :
    conditionalScalar n p x =
      (1 - p.val ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-(1 - p.val ^ 2) * ‖x‖ ^ 2 / 2) := by
  unfold conditionalScalar
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast p.gap_pos.le]
  congr 2
  ring

theorem conditionalScalar_pos (n : ℕ) (p : Parameter) (x : Outcome n) :
    0 < conditionalScalar n p x := by
  unfold conditionalScalar
  exact mul_pos (pow_pos (Real.sqrt_pos.mpr p.gap_pos) _) (Real.exp_pos _)

theorem conditionalScalar_sq (n : ℕ) (p : Parameter) (x : Outcome n) :
    conditionalScalar n p x ^ 2 =
      (1 - p.val ^ 2) ^ n * Real.exp (-(1 - p.val ^ 2) * ‖x‖ ^ 2) := by
  unfold conditionalScalar
  rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt p.gap_pos.le,
    ← Real.exp_nat_mul]
  congr 2
  ring

/-- Actual Alice POVM density relative to ordinary complex Lebesgue volume. -/
def aliceDensity (n : ℕ) (p : Parameter) (x : Outcome n) : ℝ :=
  (Real.pi ^ n)⁻¹ * ‖eveBra (opticalCoherent x) (source n p)‖ ^ 2

theorem aliceDensity_eq (n : ℕ) (p : Parameter) (x : Outcome n) :
    aliceDensity n p x = ((1 - p.val ^ 2) / Real.pi) ^ n *
      Real.exp (-(1 - p.val ^ 2) * ‖x‖ ^ 2) := by
  rw [aliceDensity, aliceBra_source, norm_smul, opticalCoherent_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, conditionalScalar_sq, div_pow]
  ring

theorem aliceDensity_eq_gaussian (n : ℕ) (p : Parameter) (x : Outcome n) :
    aliceDensity n p x = gaussianDensity n (1 - p.val ^ 2)⁻¹ x := by
  rw [aliceDensity_eq, gaussianDensity]
  simp only [mul_pow, mul_inv_rev, inv_pow, inv_inv, div_inv_eq_mul, div_pow]
  ring

theorem aliceDensity_nonneg (n : ℕ) (p : Parameter) (x : Outcome n) :
    0 ≤ aliceDensity n p x := by
  unfold aliceDensity
  positivity

theorem integrable_aliceDensity (n : ℕ) (p : Parameter) :
    Integrable (aliceDensity n p) volume := by
  change Integrable (fun x => aliceDensity n p x) volume
  simpa only [aliceDensity_eq_gaussian] using
    integrable_gaussianDensity n (inv_pos.mpr p.gap_pos)

theorem integral_aliceDensity (n : ℕ) (p : Parameter) :
    (∫ x, aliceDensity n p x ∂volume) = 1 := by
  simp only [aliceDensity_eq_gaussian, integral_gaussianDensity n (inv_pos.mpr p.gap_pos)]

/-- The gamma_s^(n) convention: (πs)^(-n) exp(-‖m‖²/s) d^(2n)m. -/
def gaussianLaw (n : ℕ) (s : ℝ) : Measure (Outcome n) :=
  volume.withDensity (fun m => ENNReal.ofReal (gaussianDensity n s m))

theorem gaussianLaw_probability (n : ℕ) {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (gaussianLaw n s) := by
  constructor
  rw [gaussianLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianDensity n hs)
      (Filter.Eventually.of_forall (gaussianDensity_nonneg n hs)),
    integral_gaussianDensity n hs, ENNReal.ofReal_one]

def aliceLaw (n : ℕ) (p : Parameter) : Measure (Outcome n) :=
  volume.withDensity (fun x => ENNReal.ofReal (aliceDensity n p x))

theorem aliceLaw_eq_gaussian (n : ℕ) (p : Parameter) :
    aliceLaw n p = gaussianLaw n (1 - p.val ^ 2)⁻¹ := by
  simp only [aliceLaw, gaussianLaw, aliceDensity_eq_gaussian]

instance aliceLaw_probability (n : ℕ) (p : Parameter) : IsProbabilityMeasure (aliceLaw n p) := by
  rw [aliceLaw_eq_gaussian]
  exact gaussianLaw_probability n (inv_pos.mpr p.gap_pos)

def conjugationIsometry (n : ℕ) : Outcome n ≃ₗᵢ[ℝ] Outcome n where
  toFun := conjugateRecord n
  invFun := conjugateRecord n
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp [conjugateRecord]
  map_smul' c x := by ext i; simp [conjugateRecord, Complex.real_smul]
  norm_map' := conjugateRecord_norm n

theorem preparation_inverse (n : ℕ) (p : Parameter) (x : Outcome n) :
    (p.val : ℂ)⁻¹ • conjugateRecord n (preparation n p x) = x := by
  ext i
  simp only [preparation, conjugateRecord_apply, PiLp.smul_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr p.pos.ne') _

theorem preparation_right_inverse (n : ℕ) (p : Parameter) (m : Outcome n) :
    preparation n p ((p.val : ℂ)⁻¹ • conjugateRecord n m) = m := by
  ext i
  simp only [preparation, conjugateRecord_apply, PiLp.smul_apply, smul_eq_mul,
    map_mul, map_inv₀, Complex.conj_ofReal, starRingEnd_self_apply]
  exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr p.pos.ne') _

def preparationEquiv (n : ℕ) (p : Parameter) : Outcome n ≃ₗ[ℝ] Outcome n where
  toFun := preparation n p
  invFun m := (p.val : ℂ)⁻¹ • conjugateRecord n m
  left_inv := preparation_inverse n p
  right_inv := preparation_right_inverse n p
  map_add' x y := by ext i; simp [preparation, conjugateRecord]
  map_smul' c x := by ext i; simp [preparation, conjugateRecord, Complex.real_smul, mul_left_comm]

def preparationMeasurableEquiv (n : ℕ) (p : Parameter) : Outcome n ≃ᵐ Outcome n :=
  (preparationEquiv n p).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

@[simp] theorem preparationMeasurableEquiv_apply (n : ℕ) (p : Parameter) (x : Outcome n) :
    preparationMeasurableEquiv n p x = preparation n p x := rfl

theorem preparation_toLinearMap (n : ℕ) (p : Parameter) :
    (preparationEquiv n p).toLinearMap = p.val • (conjugationIsometry n).toLinearMap := by
  ext x i
  simp [preparationEquiv, preparation, conjugationIsometry, Complex.real_smul]

theorem real_dimension (n : ℕ) : Module.finrank ℝ (Outcome n) = 2 * n := by
  rw [finrank_real_of_complex]
  simp [Outcome]

/-- The absolute real Jacobian is λ^(2n), including the conjugation reflection. -/
theorem preparation_abs_det (n : ℕ) (p : Parameter) :
    |(preparationEquiv n p).toLinearMap.det| = p.val ^ (2 * n) := by
  have hc : (conjugationIsometry n).toLinearMap.normDet = 1 :=
    (conjugationIsometry n).toLinearIsometry.normDet_eq_one
  rw [preparation_toLinearMap, LinearMap.det_smul, abs_mul,
    abs_of_pos (pow_pos p.pos _), ← LinearMap.normDet_eq_abs_det, hc, mul_one, real_dimension]

/-- Exact Lebesgue pushforward under M = λ conjugate(X). -/
theorem preparation_map_volume (n : ℕ) (p : Parameter) :
    Measure.map (preparation n p) volume =
      ENNReal.ofReal ((p.val ^ (2 * n))⁻¹) • (volume : Measure (Outcome n)) := by
  have hd : (preparationEquiv n p).toLinearMap.det ≠ 0 := by
    intro h
    have ha := preparation_abs_det n p
    rw [h, abs_zero] at ha
    exact (pow_pos p.pos (2 * n)).ne' ha.symm
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Outcome n)) hd
  simp only [abs_inv, preparation_abs_det] at h
  convert h using 1
  rfl

/-- Literal modulation variance in Section 10. -/
def modulationVariance (p : Parameter) : ℝ := p.val ^ 2 / (1 - p.val ^ 2)

theorem modulationVariance_pos (p : Parameter) : 0 < modulationVariance p :=
  div_pos (sq_pos_of_pos p.pos) p.gap_pos

/-- Density/Jacobian equality, with all normalization factors retained. -/
theorem density_change (n : ℕ) (p : Parameter) (x : Outcome n) :
    aliceDensity n p x = p.val ^ (2 * n) *
      gaussianDensity n (modulationVariance p) (preparation n p x) := by
  have hp0 : p.val ≠ 0 := p.pos.ne'
  have hq : 1 - p.val ^ 2 ≠ 0 := p.gap_pos.ne'
  rw [aliceDensity_eq, gaussianDensity, preparation_norm_sq, modulationVariance]
  have he : -(p.val ^ 2 * ‖x‖ ^ 2) / (p.val ^ 2 / (1 - p.val ^ 2)) =
      -(1 - p.val ^ 2) * ‖x‖ ^ 2 := by field_simp [hp0]
  rw [he]
  have hc : ((1 - p.val ^ 2) / Real.pi) ^ n =
      p.val ^ (2 * n) * ((Real.pi * (p.val ^ 2 / (1 - p.val ^ 2))) ^ n)⁻¹ := by
    rw [pow_mul, mul_pow, div_pow, div_pow, mul_inv_rev, inv_div]
    field_simp [hp0, hq, Real.pi_ne_zero]
  rw [hc]
  ring

/-- Pushforward of a weighted measure by a measurable equivalence. -/
theorem map_weighted_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) (f : B → ENNReal) :
    Measure.map e (μ.withDensity (f ∘ e)) = (Measure.map e μ).withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, e.restrict_map, e.measurableEmbedding.lintegral_map]
  rfl

/-- Exact normalized preparation law, rather than proportionality of densities. -/
theorem preparation_map_aliceLaw (n : ℕ) (p : Parameter) :
    Measure.map (preparation n p) (aliceLaw n p) = gaussianLaw n (modulationVariance p) := by
  let J := ENNReal.ofReal (p.val ^ (2 * n))
  let f := fun m : Outcome n => ENNReal.ofReal (gaussianDensity n (modulationVariance p) m)
  have he : aliceLaw n p = J • volume.withDensity (f ∘ preparationMeasurableEquiv n p) := by
    rw [aliceLaw, ← withDensity_smul' J _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    change ENNReal.ofReal (aliceDensity n p x) = J * f (preparation n p x)
    rw [density_change, ENNReal.ofReal_mul (pow_nonneg p.pos.le _)]
  rw [he, Measure.map_smul]
  change J • Measure.map (preparationMeasurableEquiv n p)
    (volume.withDensity (f ∘ preparationMeasurableEquiv n p)) = _
  rw [map_weighted_comp]
  change J • (Measure.map (preparation n p) volume).withDensity f = _
  rw [preparation_map_volume, withDensity_smul_measure, smul_smul]
  have hj : J * ENNReal.ofReal ((p.val ^ (2 * n))⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg p.pos.le _), mul_inv_cancel₀ (pow_ne_zero _ p.pos.ne'),
      ENNReal.ofReal_one]
  rw [hj, one_smul]
  rfl

@[simp] theorem preparationMeasurableEquiv_symm_apply (n : ℕ) (p : Parameter) (m : Outcome n) :
    (preparationMeasurableEquiv n p).symm m = (p.val : ℂ)⁻¹ • conjugateRecord n m := rfl

/-- Drawing the exact Gaussian modulation and recording conjugate(M)/λ gives
precisely Alice's original heterodyne law. -/
theorem inverse_map_gaussianLaw (n : ℕ) (p : Parameter) :
    Measure.map (preparationMeasurableEquiv n p).symm
      (gaussianLaw n (modulationVariance p)) = aliceLaw n p := by
  rw [← preparation_map_aliceLaw]
  change Measure.map (preparationMeasurableEquiv n p).symm
    (Measure.map (preparationMeasurableEquiv n p) (aliceLaw n p)) = _
  rw [Measure.map_map (preparationMeasurableEquiv n p).symm.measurable
    (preparationMeasurableEquiv n p).measurable]
  simp

end CVQKD.Parallel.SourceReplacement
