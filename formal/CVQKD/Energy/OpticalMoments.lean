import CVQKD.Energy.GammaTail
import CVQKD.Energy.PolarIntegral
import CVQKD.Heterodyne.CoefficientMoments

/-! Exact ball moments of the already constructed ordinary optical occupation
coefficients. Polar disintegration reduces the radial integral to Gamma;
the existing full optical moments fix every angular factor, including zero
off-diagonal factors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
theorem amplitude_real_finrank : Module.finrank ℝ (Amplitudes M) = 2 * Fintype.card M := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Amplitudes M)]
  simp

omit [DecidableEq M] in
theorem exponentialCoeff_real_smul (r : ℝ) (α : Amplitudes M) (d : Occupation M) :
    exponentialCoeff (r • α) d = (r ^ d.degree : ℝ) • exponentialCoeff α d := by
  simp only [exponentialCoeff, PiLp.smul_apply, Complex.real_smul, mul_pow,
    Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
  push_cast
  ring

omit [DecidableEq M] in
theorem opticalCoeff_pair_radial (α : Amplitudes M) (d e : Occupation M) :
    conj (opticalCoeff α d) * opticalCoeff α e =
      (Real.exp (-‖α‖ ^ 2) : ℂ) *
        (conj (exponentialCoeff α d) * exponentialCoeff α e) := by
  have he : (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) =
      (Real.exp (-‖α‖ ^ 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  simp only [opticalCoeff, map_mul, Complex.conj_ofReal]
  calc
    _ = ((Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ)) *
        (conj (exponentialCoeff α d) * exponentialCoeff α e) := by ring
    _ = _ := by rw [he]

def angularCoeffMoment (d e : Occupation M) : ℂ :=
  ∫ u : sphere (0 : Amplitudes M) 1,
    conj (exponentialCoeff u.val d) * exponentialCoeff u.val e
      ∂(volume : Measure (Amplitudes M)).toSphere

omit [DecidableEq M] in
theorem exponentialCoeff_pair_homogeneous (r : ℝ) (α : Amplitudes M) (d e : Occupation M) :
    conj (exponentialCoeff (r • α) d) * exponentialCoeff (r • α) e =
      (r ^ (d.degree + e.degree) : ℝ) •
        (conj (exponentialCoeff α d) * exponentialCoeff α e) := by
  rw [exponentialCoeff_real_smul, exponentialCoeff_real_smul]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, pow_add, Complex.ofReal_mul]
  ring

def radialGaussianMoment (m k : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (2 * m - 1 + k) * Real.exp (-r ^ 2)

theorem radialGaussianMoment_eq_gamma (m k : ℕ) :
    radialGaussianMoment m k =
      (1 / 2 : ℝ) * Real.Gamma (((2 * m - 1 + k : ℕ) : ℝ) / 2 + 1 / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * m - 1 + k : ℕ))
    (by norm_num) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  convert! h using 1
  congr 2
  ring

theorem radialGaussianMoment_pos (m k : ℕ) : 0 < radialGaussianMoment m k := by
  rw [radialGaussianMoment_eq_gamma]
  exact mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))

theorem radialGaussianMoment_diagonal {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    radialGaussianMoment m (2 * L) = (1 / 2 : ℝ) * (m + L - 1).factorial := by
  rw [radialGaussianMoment_eq_gamma]
  have hn : (2 * m - 1 + 2 * L : ℕ) = 2 * (m + L - 1) + 1 := by omega
  rw [hn]
  push_cast
  have he : (2 * ((m + L - 1 : ℕ) : ℝ) + 1) / 2 + 1 / 2 =
      ((m + L - 1 : ℕ) : ℝ) + 1 := by ring
  rw [he, Real.Gamma_nat_eq_factorial]

variable [Nonempty M]

omit [DecidableEq M] in
/-- The same angular moment as in the ball is fixed by the full, already
proved occupation-coefficient orthogonality relation. -/
theorem opticalCoeff_pair_integral_polar (d e : Occupation M) :
    (∫ α : Amplitudes M, conj (opticalCoeff α d) * opticalCoeff α e) =
      (radialGaussianMoment (Fintype.card M) (d.degree + e.degree) : ℂ) *
        angularCoeffMoment d e := by
  have hi : Integrable (fun α : Amplitudes M => (Real.exp (-‖α‖ ^ 2) : ℂ) *
      (conj (exponentialCoeff α d) * exponentialCoeff α e)) volume :=
    (integrable_opticalCoeff_inner d e).congr
      (Filter.Eventually.of_forall (fun α => opticalCoeff_pair_radial α d e))
  simp_rw [opticalCoeff_pair_radial]
  rw [integral_homogeneous_radial volume
    (fun α : Amplitudes M => conj (exponentialCoeff α d) * exponentialCoeff α e)
    (fun r => (Real.exp (-r ^ 2) : ℂ)) (d.degree + e.degree)
    (fun r _ α => exponentialCoeff_pair_homogeneous r α d e) hi]
  rw [amplitude_real_finrank]
  congr 1
  simp only [Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal,
    radialGaussianMoment]

end CVQKD.Energy
