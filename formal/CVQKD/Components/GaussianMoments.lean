import CVQKD.Heterodyne.GaussianMoments
import CVQKD.VirtualSymmetry.GaussianLaw
import CVQKD.Components.ClassicalGaussian

/-!
# Exact moments of the original isotropic complex Gaussian density

The variance parameter may be any positive real number. All integrability
statements are absolute Bochner integrability with ordinary complex Lebesgue
volume. The normalization is the original `(π s)⁻¹` in one complex coordinate.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace CVQKD.Components
open CVQKD.VirtualSymmetry

/-- A normalized scalar complex Gaussian monomial, with the density written
explicitly and with independent conjugate and holomorphic degrees. -/
def scalarGaussianMoment (s : ℝ) (p q : ℕ) (z : ℂ) : ℂ :=
  (((Real.pi * s)⁻¹ * Real.exp (-‖z‖ ^ 2 / s) : ℝ) : ℂ) * conj z ^ p * z ^ q

private theorem norm_scalarGaussianMoment {s : ℝ} (hs : 0 < s) (p q : ℕ) (z : ℂ) :
    ‖scalarGaussianMoment s p q z‖ =
      (Real.pi * s)⁻¹ * (‖z‖ ^ (p + q) * Real.exp (-‖z‖ ^ 2 / s)) := by
  simp only [scalarGaussianMoment, norm_mul, norm_pow, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity :
      0 < (Real.pi * s)⁻¹), abs_of_pos (Real.exp_pos _), pow_add]
  ring

/-- Absolute integrability of every normalized scalar Gaussian monomial. -/
theorem integrable_scalarGaussianMoment {s : ℝ} (hs : 0 < s) (p q : ℕ) :
    Integrable (scalarGaussianMoment s p q) := by
  have hc : Continuous (scalarGaussianMoment s p q) := by
    unfold scalarGaussianMoment
    fun_prop
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  simp_rw [norm_scalarGaussianMoment hs]
  apply Integrable.const_mul
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (p + q : ℕ))
    (b := s⁻¹) (by norm_num)
    (lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (Nat.cast_nonneg _)) (inv_pos.mpr hs)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  have he (z : ℂ) : -s⁻¹ * ‖z‖ ^ 2 = -‖z‖ ^ 2 / s := by ring
  simp_rw [he] at h
  apply Integrable.of_integral_ne_zero
  rw [h]
  exact ne_of_gt (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (inv_pos.mpr hs) _))
    (Real.Gamma_pos_of_pos (by positivity)))

private def scalarPhaseIsometry (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ u
    (by intro h; simp [h] at hu)).restrictScalars ℝ
  norm_map' z := by simp [hu]

private theorem scalarGaussianMoment_phase (s : ℝ) (p q : ℕ) (u z : ℂ) (hu : ‖u‖ = 1) :
    scalarGaussianMoment s p q (u * z) =
      (conj u ^ p * u ^ q) * scalarGaussianMoment s p q z := by
  simp only [scalarGaussianMoment, norm_mul, hu, one_mul, map_mul, mul_pow]
  ring

private theorem integral_scalarGaussianMoment_offDiagonal (s : ℝ) (p q : ℕ) (hpq : p ≠ q) :
    (∫ z : ℂ, scalarGaussianMoment s p q z) = 0 := by
  let I : ℂ := ∫ z, scalarGaussianMoment s p q z
  have hi (u : ℂ) (hu : ‖u‖ = 1) : (conj u ^ p * u ^ q) * I = I := by
    have h := (scalarPhaseIsometry u hu).measurePreserving.integral_comp
      (scalarPhaseIsometry u hu).toHomeomorph.measurableEmbedding
      (scalarGaussianMoment s p q)
    change (∫ z, scalarGaussianMoment s p q (u * z)) = I at h
    simp_rw [scalarGaussianMoment_phase s p q u _ hu] at h
    simpa only [integral_const_mul, I] using h
  have hav : Real.circleAverage (fun u : ℂ => conj u ^ p * u ^ q * I) 0 1 = I := by
    calc
      _ = Real.circleAverage (fun _ : ℂ => I) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro u hu
        exact hi u (by simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hu)
      _ = I := Real.circleAverage_const I 0 1
  have hmul : Real.circleAverage (fun u : ℂ => conj u ^ p * u ^ q * I) 0 1 =
      Real.circleAverage (fun u : ℂ => conj u ^ p * u ^ q) 0 1 * I := by
    simp only [Real.circleAverage_def, intervalIntegral.integral_mul_const, smul_mul_assoc]
  rw [CVQKD.Resolution.circleAverage_conj_pow_mul_pow, if_neg hpq, zero_mul] at hmul
  exact hav.symm.trans hmul

private theorem scalarGaussianMoment_diagonal (s : ℝ) (p : ℕ) (z : ℂ) :
    scalarGaussianMoment s p p z =
      ((Real.pi * s)⁻¹ * (‖z‖ ^ (2 * p) * Real.exp (-‖z‖ ^ 2 / s)) : ℝ) := by
  rw [scalarGaussianMoment, mul_assoc, ← mul_pow, mul_comm (conj z), Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rw [pow_mul]
  ring

private theorem integral_scalarGaussianMoment_diagonal {s : ℝ} (hs : 0 < s) (p : ℕ) :
    (∫ z : ℂ, scalarGaussianMoment s p p z) = ((s ^ p * p.factorial : ℝ) : ℂ) := by
  simp_rw [scalarGaussianMoment_diagonal]
  rw [integral_complex_ofReal, integral_const_mul]
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * p : ℕ))
    (b := s⁻¹) (by norm_num)
    (lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (Nat.cast_nonneg _)) (inv_pos.mpr hs)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  have he (z : ℂ) : -s⁻¹ * ‖z‖ ^ 2 = -‖z‖ ^ 2 / s := by ring
  simp_rw [he] at h
  have harg : (((2 * p : ℕ) : ℝ) + 2) / 2 = (p : ℝ) + 1 := by push_cast; ring
  have hneg : -(((2 * p : ℕ) : ℝ) + 2) / 2 = -((p + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [harg, hneg, Real.rpow_neg (by positivity), Real.rpow_natCast,
    inv_pow, inv_inv, Real.Gamma_nat_eq_factorial] at h
  rw [h]
  congr 1
  field_simp
  ring

/-- The normalized complex Gaussian monomial formula at arbitrary positive
variance. The off-diagonal moments vanish without any degree restriction. -/
theorem integral_scalarGaussianMoment {s : ℝ} (hs : 0 < s) (p q : ℕ) :
    (∫ z : ℂ, scalarGaussianMoment s p q z) =
      if p = q then ((s ^ p * p.factorial : ℝ) : ℂ) else 0 := by
  by_cases hpq : p = q
  · subst q
    simpa using integral_scalarGaussianMoment_diagonal hs p
  · rw [if_neg hpq]
    exact integral_scalarGaussianMoment_offDiagonal s p q hpq

/-- A finite-coordinate Gaussian monomial of the original isotropic density. -/
def gaussianVectorMoment (n : ℕ) (s : ℝ) (p q : Fin n → ℕ) (y : Outcome n) : ℂ :=
  (gaussianDensity n s y : ℂ) * ∏ r : Fin n, conj (y r) ^ p r * y r ^ q r

private theorem gaussianVectorMoment_eq_prod (n : ℕ) (s : ℝ)
    (p q : Fin n → ℕ) (y : Outcome n) :
    gaussianVectorMoment n s p q y =
      ∏ r : Fin n, scalarGaussianMoment s (p r) (q r) (y r) := by
  simp only [gaussianVectorMoment, gaussianDensity_eq_prod, scalarGaussianMoment,
    scalarGaussianDensity, Finset.prod_mul_distrib]
  push_cast
  simp only [Finset.prod_mul_distrib]
  ring

/-- Absolute Bochner integrability of every finite-coordinate monomial against
the literal original complex Gaussian density. -/
theorem integrable_gaussianVectorMoment (n : ℕ) {s : ℝ} (hs : 0 < s)
    (p q : Fin n → ℕ) : Integrable (gaussianVectorMoment n s p q) := by
  have hf : Integrable (fun x : Fin n → ℂ =>
      ∏ r : Fin n, scalarGaussianMoment s (p r) (q r) (x r)) :=
    Integrable.fintype_prod (fun r => integrable_scalarGaussianMoment hs (p r) (q r))
  have hc := (complex_volume_preserving_ofLp (Fin n)).integrable_comp_of_integrable hf
  apply hc.congr
  filter_upwards with y
  exact (gaussianVectorMoment_eq_prod n s p q y).symm

/-- Exact arbitrary-degree coordinate moment formula, with the original
complex Euclidean volume normalization. -/
theorem integral_gaussianVectorMoment (n : ℕ) {s : ℝ} (hs : 0 < s)
    (p q : Fin n → ℕ) :
    (∫ y : Outcome n, gaussianVectorMoment n s p q y) =
      ∏ r : Fin n, if p r = q r then ((s ^ p r * (p r).factorial : ℝ) : ℂ) else 0 := by
  simp_rw [gaussianVectorMoment_eq_prod]
  have he := (complex_volume_preserving_ofLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurableEmbedding
    (fun x : Fin n → ℂ => ∏ r : Fin n, scalarGaussianMoment s (p r) (q r) (x r))
  rw [he, integral_fintype_prod_volume_eq_prod
    (fun (r : Fin n) (z : ℂ) => scalarGaussianMoment s (p r) (q r) z)]
  simp_rw [integral_scalarGaussianMoment hs]

private def coordinateDegree {n : ℕ} (i r : Fin n) : ℕ := if r = i then 1 else 0

private theorem prod_pow_coordinateDegree {n : ℕ} (i : Fin n) (f : Fin n → ℂ) :
    (∏ r : Fin n, f r ^ coordinateDegree i r) = f i := by
  simp only [coordinateDegree, apply_ite, pow_one, pow_zero,
    Finset.prod_ite_eq', Finset.mem_univ, if_true]

private theorem gaussianVectorMoment_first (n : ℕ) (s : ℝ) (i : Fin n) (y : Outcome n) :
    gaussianVectorMoment n s (fun _ => 0) (coordinateDegree i) y =
      y i * (gaussianDensity n s y : ℂ) := by
  simp only [gaussianVectorMoment, pow_zero, one_mul, prod_pow_coordinateDegree]
  exact mul_comm _ _

/-- Absolute integrability of a coordinate times the original density. -/
theorem integrable_gaussianDensity_first (n : ℕ) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    Integrable (fun y : Outcome n => y i * (gaussianDensity n s y : ℂ)) := by
  have hi := integrable_gaussianVectorMoment n hs (fun _ => 0) (coordinateDegree i)
  have he : gaussianVectorMoment n s (fun _ => 0) (coordinateDegree i) =
      (fun y : Outcome n => y i * (gaussianDensity n s y : ℂ)) :=
    funext (gaussianVectorMoment_first n s i)
  rwa [he] at hi

/-- Every original Gaussian coordinate has exactly zero first moment. -/
theorem integral_gaussianDensity_first (n : ℕ) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    (∫ y : Outcome n, y i * (gaussianDensity n s y : ℂ)) = 0 := by
  have hi := integral_gaussianVectorMoment n hs (fun _ => 0) (coordinateDegree i)
  simp_rw [gaussianVectorMoment_first] at hi
  rw [hi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coordinateDegree])

private theorem gaussianVectorMoment_covariance (n : ℕ) (s : ℝ)
    (i j : Fin n) (y : Outcome n) :
    gaussianVectorMoment n s (coordinateDegree i) (coordinateDegree j) y =
      conj (y i) * y j * (gaussianDensity n s y : ℂ) := by
  simp only [gaussianVectorMoment, Finset.prod_mul_distrib, prod_pow_coordinateDegree]
  ring

/-- Absolute integrability of every conjugate coordinate product. -/
theorem integrable_gaussianDensity_covariance (n : ℕ) {s : ℝ} (hs : 0 < s) (i j : Fin n) :
    Integrable (fun y : Outcome n => conj (y i) * y j * (gaussianDensity n s y : ℂ)) := by
  have hi := integrable_gaussianVectorMoment n hs (coordinateDegree i) (coordinateDegree j)
  have he : gaussianVectorMoment n s (coordinateDegree i) (coordinateDegree j) =
      (fun y : Outcome n => conj (y i) * y j * (gaussianDensity n s y : ℂ)) :=
    funext (gaussianVectorMoment_covariance n s i j)
  rwa [he] at hi

/-- Exact complex covariance of the literal isotropic Gaussian density. -/
theorem integral_gaussianDensity_covariance (n : ℕ) {s : ℝ} (hs : 0 < s) (i j : Fin n) :
    (∫ y : Outcome n, conj (y i) * y j * (gaussianDensity n s y : ℂ)) =
      if i = j then (s : ℂ) else 0 := by
  have hi := integral_gaussianVectorMoment n hs (coordinateDegree i) (coordinateDegree j)
  simp_rw [gaussianVectorMoment_covariance] at hi
  rw [hi]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    calc
      _ = ∏ r : Fin n, if r = i then (s : ℂ) else 1 := by
        apply Finset.prod_congr rfl
        intro r hr
        by_cases hri : r = i <;> simp [coordinateDegree, hri]
      _ = (s : ℂ) := by simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]
  · rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coordinateDegree, hij])

private theorem gaussianVectorMoment_pseudocovariance (n : ℕ) (s : ℝ)
    (i j : Fin n) (y : Outcome n) :
    gaussianVectorMoment n s (fun _ => 0)
        (fun r => coordinateDegree i r + coordinateDegree j r) y =
      y i * y j * (gaussianDensity n s y : ℂ) := by
  simp only [gaussianVectorMoment, pow_zero, one_mul, pow_add,
    Finset.prod_mul_distrib, prod_pow_coordinateDegree]
  ring

/-- Absolute integrability of every unconjugated coordinate product. -/
theorem integrable_gaussianDensity_pseudocovariance (n : ℕ) {s : ℝ} (hs : 0 < s)
    (i j : Fin n) :
    Integrable (fun y : Outcome n => y i * y j * (gaussianDensity n s y : ℂ)) := by
  have hi := integrable_gaussianVectorMoment n hs (fun _ => 0)
    (fun r => coordinateDegree i r + coordinateDegree j r)
  have he : gaussianVectorMoment n s (fun _ => 0)
        (fun r => coordinateDegree i r + coordinateDegree j r) =
      (fun y : Outcome n => y i * y j * (gaussianDensity n s y : ℂ)) :=
    funext (gaussianVectorMoment_pseudocovariance n s i j)
  rwa [he] at hi

/-- Every unconjugated second coordinate moment is exactly zero. -/
theorem integral_gaussianDensity_pseudocovariance (n : ℕ) {s : ℝ} (hs : 0 < s)
    (i j : Fin n) :
    (∫ y : Outcome n, y i * y j * (gaussianDensity n s y : ℂ)) = 0 := by
  have hi := integral_gaussianVectorMoment n hs (fun _ => 0)
    (fun r => coordinateDegree i r + coordinateDegree j r)
  simp_rw [gaussianVectorMoment_pseudocovariance] at hi
  rw [hi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases hij : i = j <;> simp [coordinateDegree, hij]

private theorem gaussianDensity_second_complex (n : ℕ) (s : ℝ) (i : Fin n) (y : Outcome n) :
    conj (y i) * y i * (gaussianDensity n s y : ℂ) =
      ((‖y i‖ ^ 2 * gaussianDensity n s y : ℝ) : ℂ) := by
  rw [mul_comm (conj (y i)) (y i), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul]

/-- Absolute real integrability of each squared coordinate magnitude. -/
theorem integrable_gaussianDensity_second (n : ℕ) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    Integrable (fun y : Outcome n => ‖y i‖ ^ 2 * gaussianDensity n s y) := by
  have hi := Complex.reCLM.integrable_comp (integrable_gaussianDensity_covariance n hs i i)
  simpa only [Function.comp_apply, Complex.reCLM_apply,
    gaussianDensity_second_complex, Complex.ofReal_re] using hi

/-- The variance parameter is exactly the coordinate second absolute moment. -/
theorem integral_gaussianDensity_second (n : ℕ) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    (∫ y : Outcome n, ‖y i‖ ^ 2 * gaussianDensity n s y) = s := by
  have hi := integral_gaussianDensity_covariance n hs i i
  simp_rw [gaussianDensity_second_complex] at hi
  rw [integral_complex_ofReal] at hi
  exact Complex.ofReal_injective hi

end CVQKD.Components
