import CVQKD.Components.OpticalRegrouping
import CVQKD.Components.ProductGaussianIntegral

/-! Exact integration of the original full retained-Eve optical kernel.
The scalar factors are derived from the unchanged occupation-space ket. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def honestExponent (Λ : ParameterMatrix) (x y : ℂ) : ℝ :=
  -‖x‖ ^ 2 - ‖y‖ ^ 2 + 2 * (Λ 0 0 * conj x * y).re

def honestFactor (n : ℕ) (Λ : ParameterMatrix) (z : Records n) : ℝ :=
  ∏ r : Fin n, Real.exp (honestExponent Λ (z.1 r) (z.2 r))

private theorem full_exponent_split (n : ℕ) (Λ : ParameterMatrix)
    (z : Records n) (β : Amplitudes (ABModes n)) :
    -‖fullAmplitude n (recordAmplitude n z.1 z.2) β‖ ^ 2 +
        2 * (opticalCoupling n Λ (fullAmplitude n (recordAmplitude n z.1 z.2) β)).re =
      ∑ r : Fin n,
        (honestExponent Λ (z.1 r) (z.2 r) +
          (-‖β (r,0)‖ ^ 2 - ‖β (r,1)‖ ^ 2 +
            2 * ((Λ 0 1 * conj (z.1 r)) * conj (β (r,0)) +
              (Λ 1 0 * z.2 r) * conj (β (r,1)) +
              Λ 1 1 * conj (β (r,0)) * conj (β (r,1))).re)) := by
  rw [fullAmplitude_norm_sq, recordAmplitude_norm_sq, opticalCoupling_full_record]
  have he (r : Fin n) :
      honestExponent Λ (z.1 r) (z.2 r) +
        (-‖β (r,0)‖ ^ 2 - ‖β (r,1)‖ ^ 2 +
          2 * ((Λ 0 1 * conj (z.1 r)) * conj (β (r,0)) +
            (Λ 1 0 * z.2 r) * conj (β (r,1)) +
            Λ 1 1 * conj (β (r,0)) * conj (β (r,1))).re) =
        -‖z.1 r‖ ^ 2 - ‖z.2 r‖ ^ 2 - ‖β (r,0)‖ ^ 2 - ‖β (r,1)‖ ^ 2 +
          2 * (Λ 0 0 * conj (z.1 r) * z.2 r +
            Λ 0 1 * conj (z.1 r) * conj (β (r,0)) +
            Λ 1 0 * conj (β (r,1)) * z.2 r +
            Λ 1 1 * conj (β (r,1)) * conj (β (r,0))).re := by
    simp only [honestExponent, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [he]
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.add_re, Complex.re_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 1
  ring

theorem fullOpticalWeight_factorization (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (z : Records n) (β : Amplitudes (ABModes n)) :
    ‖opticalGaussianAmplitude n Λ
      (fullAmplitude n (recordAmplitude n z.1 z.2) β)‖ ^ 2 =
      (normalizingDeterminant Λ ^ n * honestFactor n Λ z) *
        ∏ r : Fin n, twoModeGaussian (Λ 0 1 * conj (z.1 r)) (Λ 1 0 * z.2 r)
          (Λ 1 1) (β (r,0)) (β (r,1)) := by
  rw [← opticalCoherent_inner_normalizedCoherent n hn Λ hΛ,
    opticalCoherent_inner_normalizedCoherent_norm_sq n hn Λ hΛ,
    full_exponent_split, Real.exp_sum]
  simp only [Real.exp_add, Finset.prod_mul_distrib, honestFactor, twoModeGaussian]
  ring

/-- Exact partial-trace identity obtained by ordinary optical Parseval on
the entire retained canonical copy. -/
theorem componentDensity_trace_opticalIntegral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (z : Records n) :
    realTrace (componentDensity n Set.univ Λ z) =
      (Real.pi ^ (4 * n))⁻¹ * ∫ β : Amplitudes (ABModes n),
        ‖opticalGaussianAmplitude n Λ
          (fullAmplitude n (recordAmplitude n z.1 z.2) β)‖ ^ 2 := by
  have hi := integral_opticalAmplitude_norm_sq_volume (retainedVector n Λ z)
  simp only [opticalAmplitude, retainedVector_opticalKernel n hn Λ hΛ,
    ABModes, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm n 2] at hi
  rw [componentDensity_univ_trace, hi]
  rw [show 4 * n = 2 * n + 2 * n by omega, pow_add]
  field_simp

/-- The fully evaluated Eve integral, before rewriting finite matrix entries
as covariance parameters. The last entry condition is discharged by the
matrix-ball algebra when this helper is applied to the actual endpoint. -/
theorem componentDensity_trace_product (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hh : ‖Λ 1 1‖ ^ 2 < 1) (z : Records n) :
    realTrace (componentDensity n Set.univ Λ z) =
      (Real.pi ^ (4 * n))⁻¹ * (normalizingDeterminant Λ ^ n * honestFactor n Λ z) *
        ∏ r : Fin n, (Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) *
          Real.exp (‖Λ 1 0 * z.2 r‖ ^ 2 +
            ‖Λ 0 1 * conj (z.1 r) + Λ 1 1 * conj (Λ 1 0 * z.2 r)‖ ^ 2 /
              (1 - ‖Λ 1 1‖ ^ 2)) := by
  rw [componentDensity_trace_opticalIntegral n hn Λ hΛ]
  simp_rw [fullOpticalWeight_factorization n hn Λ hΛ]
  rw [integral_const_mul, integral_productTwoModeGaussian _ _ _ hh]
  ring

end CVQKD.Components
