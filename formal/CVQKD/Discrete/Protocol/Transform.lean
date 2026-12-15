import CVQKD.Discrete.Protocol.TiltMeasure
import CVQKD.Discrete.Protocol.Frame

/-! An exact identity of retained vectors for the affine change of variables.
The common phase is kept until after superposition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution
  CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ} (T : OpticalTilt)


def OpticalTilt.rescale (z : Records n) : Records n := (T.u • z.1, T.v • z.2)

def OpticalTilt.phase (z : Records n) : ℂ :=
  ((-T.s * (T.h * ‖z.1‖^2 + ‖z.2‖^2) / 2 : ℝ) : ℂ) +
    ↑T.s * ↑T.a * inner ℂ z.1 z.2

def OpticalTilt.multiplier (z : Records n) : ℂ :=
  (↑(T.u*T.v) : ℂ)^n * Complex.exp (T.phase (T.rescale z))

theorem OpticalTilt.weight_prefactor {X : ParameterMatrix} (hX : X ∈ matrixBall) (n : ℕ) :
    T.weight n X * (coherentPrefactor n (T.F X) : ℂ) =
      (↑(T.u*T.v) : ℂ)^n * (coherentPrefactor n X : ℂ) := by
  have hr := normalizingDeterminant_pos_of_mem hX
  have hr' := normalizingDeterminant_pos_of_mem (T.image hX)
  have hd := T.D_pos hX
  have hu := T.hu
  have hv := T.hv
  have hj := T.J_pos
  have he : (Real.sqrt (T.D X))⁻¹ * Real.sqrt (normalizingDeterminant (T.F X)) =
      T.u*T.v * Real.sqrt (normalizingDeterminant X) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, inv_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hr'.le, mul_pow _ (Real.sqrt _),
      Real.sq_sqrt hr.le, show (T.u*T.v)^2 = 1 / T.J from (eq_div_iff hj.ne').mpr T.J_relation]
    unfold OpticalTilt.D
    field_simp
  unfold OpticalTilt.weight coherentPrefactor
  rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow, he, mul_pow]

theorem OpticalTilt.coupling (X : ParameterMatrix) (z : Records n) (β : Amplitudes (ABModes n)) :
    opticalCoupling n (T.F X) (fullAmplitude n (recordAmplitude n z.1 z.2) β) =
      opticalCoupling n X (fullAmplitude n
        (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β) +
      ↑T.s * ↑T.a * inner ℂ (T.rescale z).1 (T.rescale z).2 := by
  rw [opticalCoupling_full_record, opticalCoupling_full_record, PiLp.inner_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [OpticalTilt.rescale, OpticalTilt.F, shifted, bank, corner, Matrix.mul_diagonal,
    Matrix.diagonal_mul, RCLike.inner_apply, Complex.real_smul]
  ring

theorem OpticalTilt.gaussian (z : Records n) (β : Amplitudes (ABModes n)) :
    -‖fullAmplitude n (recordAmplitude n z.1 z.2) β‖ ^ 2 / 2 =
      -T.s * (T.h * ‖(T.rescale z).1‖^2 + ‖(T.rescale z).2‖^2) / 2 +
      -‖fullAmplitude n (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β‖ ^ 2 / 2 := by
  simp only [fullAmplitude_norm_sq, recordAmplitude_norm_sq, OpticalTilt.rescale, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination (‖z.1‖^2 / 2) * T.hp + (‖z.2‖^2 / 2) * T.hq

theorem OpticalTilt.amplitude (z : Records n) (β : Amplitudes (ABModes n))
    {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    T.multiplier z * opticalGaussianAmplitude n X (fullAmplitude n
      (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β) =
    T.weight n X * opticalGaussianAmplitude n (T.F X)
      (fullAmplitude n (recordAmplitude n z.1 z.2) β) := by
  unfold opticalGaussianAmplitude OpticalTilt.multiplier OpticalTilt.phase
  rw [T.gaussian z β, T.coupling X z β, Real.exp_add,
    Complex.ofReal_mul (Real.exp _) (Real.exp _), Complex.exp_add,
    Complex.exp_add, ← Complex.ofReal_exp]
  have hw := T.weight_prefactor hX n
  linear_combination - (Real.exp (-T.s * (T.h * ‖(T.rescale z).1‖^2 + ‖(T.rescale z).2‖^2) / 2) : ℂ) *
    (Real.exp (-‖fullAmplitude n (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β‖ ^ 2 / 2) : ℂ) *
    Complex.exp (opticalCoupling n X (fullAmplitude n
      (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β)) *
    Complex.exp (↑T.s * ↑T.a * inner ℂ (T.rescale z).1 (T.rescale z).2) * hw

theorem OpticalTilt.retained (hn : 0 < n) (z : Records n)
    {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    T.multiplier z • retainedVector n X (T.rescale z) =
      T.weight n X • retainedVector n (T.F X) z := by
  apply eq_of_optical_inner_eq
  intro β
  rw [inner_smul_right, inner_smul_right, retainedVector_opticalKernel n hn X hX,
    retainedVector_opticalKernel n hn (T.F X) (T.image hX)]
  exact T.amplitude z β hX

theorem OpticalTilt.multiplier_norm (z : Records n) :
    ‖T.multiplier z‖ ^ 2 = (T.u*T.v) ^ (2*n) *
      Real.exp (-T.s * jointScore T.h T.a (T.rescale z)) := by
  rw [OpticalTilt.multiplier, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, sq_abs, Complex.norm_exp,
    ← Real.exp_nat_mul, pow_mul]
  congr 2
  simp only [OpticalTilt.phase, Complex.add_re, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, jointScore]
  push_cast
  ring

end CVQKD.Discrete
