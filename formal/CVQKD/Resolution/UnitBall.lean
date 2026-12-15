import CVQKD.Gaussian.BetaBinomial
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! Exact ordinary-Lebesgue integration on the two-complex-dimensional unit ball.
The unit-ball weight (1-‖z‖²)^m is integrable for every natural m, with literal
mass π²/((m+1)(m+2)). All nonconstant centered holomorphic monomials vanish;
finite polynomial induction gives the weighted mean-value identity.
Coordinate measure preservation is proved explicitly. No matrix-ball
reproducing identity or projected coherent resolution is assumed here. -/

noncomputable section
open MeasureTheory Set Metric
open scoped BigOperators
namespace CVQKD.Resolution
abbrev TwoComplex := EuclideanSpace ℂ (Fin 2)

@[simp] theorem twoComplex_real_finrank : Module.finrank ℝ TwoComplex = 4 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ TwoComplex]
  norm_num

def twoComplexProdIsometry : TwoComplex ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℂ)).trans
    ((LinearEquiv.finTwoArrow ℝ ℂ).trans (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).symm)
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, LinearEquiv.finTwoArrow]

@[simp] theorem twoComplexProdIsometry_apply (z : TwoComplex) :
    twoComplexProdIsometry z = WithLp.toLp 2 (z 0, z 1) := rfl

theorem twoComplex_volume_preserving_pair :
    MeasurePreserving (fun z : TwoComplex => (z 0, z 1)) := by
  exact (WithLp.volume_preserving_ofLp ℂ ℂ).comp twoComplexProdIsometry.measurePreserving

theorem twoComplex_volume_preserving_coordinates :
    MeasurePreserving (fun z : TwoComplex => (fun i => z i)) := by
  have h := (volume_preserving_finTwoArrow ℂ).symm.comp
    twoComplex_volume_preserving_pair
  convert! h using 1
  funext z i
  fin_cases i <;> rfl

theorem twoComplex_ball_volume :
    (volume : Measure TwoComplex).real (ball 0 1) = Real.pi^2 / 2 := by
  rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  norm_num
  positivity

lemma radial_beta_integral (m : ℕ) :
    (∫ r in (0 : ℝ)..1, r^3 * (1-r^2)^m) =
      (2 * ((m:ℝ)+1) * (m+2))⁻¹ := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 1) (f := fun r : ℝ => r^2) (f' := fun r => 2*r)
    (g := fun t => t * (1-t)^m)
    (fun r _ => by convert! (hasDerivAt_id r).pow 2 using 1; simp)
    (by fun_prop) (by fun_prop)
  simp only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), one_pow] at h
  have hfun : (fun r : ℝ => r^2 * (1-r^2)^m * (2*r)) =
      (fun r : ℝ => 2 * (r^3 * (1-r^2)^m)) := by funext r; ring
  rw [hfun, intervalIntegral.integral_const_mul] at h
  have hb := Gaussian.betaIntegral_eq_inv (n := m+4) (by omega) 1
  simp only [Gaussian.betaIntegral, Gaussian.betaDensity] at hb
  norm_num at hb
  ring_nf at hb
  rw [hb] at h
  have hm1 : (m:ℝ)+1 ≠ 0 := by positivity
  have hm2 : (m:ℝ)+2 ≠ 0 := by positivity
  field_simp [hm1, hm2] at h ⊢
  nlinarith

lemma integral_ball_radial (f : ℝ → ℝ) :
    (∫ z : TwoComplex in ball 0 1, f ‖z‖) =
      4 * (Real.pi^2/2) * ∫ r in Ioo (0:ℝ) 1, r^3 * f r := by
  have hleft : (∫ z : TwoComplex in ball 0 1, f ‖z‖) =
      ∫ z : TwoComplex, (Iio (1:ℝ)).indicator f ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext z
    simp [Set.indicator]
  have hright : (∫ r in Ioi (0:ℝ), r^3 • (Iio (1:ℝ)).indicator f r) =
      ∫ r in Ioo (0:ℝ) 1, r^3 * f r := by
    calc
      _ = ∫ r in Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun r => r^3 * f r) r := by
        congr 1; funext r; by_cases h : r < 1 <;> simp [Set.indicator, h]
      _ = _ := by
        rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
        rw [show Iio (1:ℝ) ∩ Ioi 0 = Ioo 0 1 by ext r; simp [and_comm]]
  rw [hleft, integral_fun_norm_addHaar (volume : Measure TwoComplex),
    twoComplex_real_finrank, twoComplex_ball_volume]
  norm_num only [Nat.reduceSub]
  rw [hright]
  simp [nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- Actual C²-ball weighted mass, with ordinary Lebesgue volume. -/
theorem integral_unitBall_weight (m : ℕ) :
    (∫ z : TwoComplex in ball 0 1, (1 - ‖z‖^2)^m) =
      Real.pi^2 / (((m:ℝ)+1) * (m+2)) := by
  rw [integral_ball_radial (fun r : ℝ => (1-r^2)^m)]
  have h := radial_beta_integral m
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h
  rw [h]
  field_simp [show (m:ℝ)+1 ≠ 0 by positivity, show (m:ℝ)+2 ≠ 0 by positivity]
  ring

/-- Integrability holds independently of the integral evaluation. -/
theorem integrableOn_unitBall_weight (m : ℕ) :
    IntegrableOn (fun z : TwoComplex => (1 - ‖z‖^2)^m) (ball 0 1) := by
  apply IntegrableOn.mono_set _ ball_subset_closedBall
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (by fun_prop)


/-- Multiplication of both complex coordinates by one unit phase, as a real
linear isometry. No change to the volume normalization is introduced. -/
def phaseIsometry (a : ℂ) (ha : ‖a‖ = 1) : TwoComplex ≃ₗᵢ[ℝ] TwoComplex where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ TwoComplex a
    (by intro h; simp [h] at ha)).restrictScalars ℝ
  norm_map' z := by simp [norm_smul, ha]

@[simp] theorem phaseIsometry_apply (a : ℂ) (ha : ‖a‖ = 1) (z : TwoComplex) :
    phaseIsometry a ha z = a • z := rfl

/-- The unit ball and ordinary Lebesgue measure are preserved by common phase. -/
theorem integral_unitBall_phase (a : ℂ) (ha : ‖a‖ = 1) (f : TwoComplex → ℂ) :
    (∫ z in ball (0 : TwoComplex) 1, f (a • z)) = ∫ z in ball (0 : TwoComplex) 1, f z := by
  have h := (phaseIsometry a ha).measurePreserving.setIntegral_preimage_emb
    (phaseIsometry a ha).toMeasurableEquiv.measurableEmbedding f (ball 0 1)
  have he : (phaseIsometry a ha) ⁻¹' ball 0 1 = ball 0 1 := by
    ext z
    simp
  simpa only [he, phaseIsometry_apply] using h

def holomorphicMonomial (a b m : ℕ) (z : TwoComplex) : ℂ :=
  z 0 ^ a * z 1 ^ b * (((1 - ‖z‖^2)^m : ℝ) : ℂ)

@[fun_prop] theorem continuous_holomorphicMonomial (a b m : ℕ) :
    Continuous (holomorphicMonomial a b m) := by
  unfold holomorphicMonomial
  fun_prop

theorem integrableOn_holomorphicMonomial (a b m : ℕ) :
    IntegrableOn (holomorphicMonomial a b m) (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (continuous_holomorphicMonomial a b m).continuousOn).mono_set ball_subset_closedBall

lemma holomorphicMonomial_phase (a b m : ℕ) (q : ℂ) (hq : ‖q‖ = 1) (z : TwoComplex) :
    holomorphicMonomial a b m (q • z) = q^(a+b) * holomorphicMonomial a b m z := by
  simp only [holomorphicMonomial, norm_smul, hq, one_mul, PiLp.smul_apply,
    smul_eq_mul, mul_pow, pow_add]
  ring

/-- Every nonconstant centered holomorphic monomial has exactly zero integral. -/
theorem integral_holomorphicMonomial_eq_zero (a b m : ℕ) (hab : a + b ≠ 0) :
    (∫ z in ball 0 1, holomorphicMonomial a b m z) = 0 := by
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((a+b+1 : ℕ) : ℂ))
  have hqprim : IsPrimitiveRoot q (a+b+1) :=
    Complex.isPrimitiveRoot_exp (a+b+1) (by omega)
  have hqn : ‖q‖ = 1 := hqprim.norm'_eq_one (by omega)
  have hqp : q^(a+b) ≠ 1 := hqprim.pow_ne_one_of_pos_of_lt hab (by omega)
  have h := integral_unitBall_phase q hqn (holomorphicMonomial a b m)
  simp_rw [holomorphicMonomial_phase a b m q hqn] at h
  rw [integral_const_mul] at h
  have hz : (q^(a+b) - 1) * (∫ z in ball 0 1, holomorphicMonomial a b m z) = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hqp)

/-- Exact weighted C² moment, including the constant and all natural exponents. -/
theorem integral_holomorphicMonomial (a b m : ℕ) :
    (∫ z in ball 0 1, holomorphicMonomial a b m z) =
      if a = 0 ∧ b = 0 then
        ((Real.pi^2 / (((m:ℝ)+1)*(m+2)) : ℝ) : ℂ) else 0 := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp only [holomorphicMonomial, pow_zero, one_mul, and_self, ite_true]
    rw [integral_complex_ofReal, integral_unitBall_weight]
  · rw [if_neg hab]
    exact integral_holomorphicMonomial_eq_zero a b m (by omega)


/-- Every finite holomorphic polynomial times the weight is integrable on C²'s
unit ball, independently of its centered-mean formula. -/
theorem integrableOn_polynomial_weight (p : MvPolynomial (Fin 2) ℂ) (m : ℕ) :
    IntegrableOn (fun z : TwoComplex => MvPolynomial.eval (fun i => z i) p *
      (((1-‖z‖^2)^m : ℝ) : ℂ)) (ball 0 1) := by
  have hp : Continuous (fun z : TwoComplex => MvPolynomial.eval (fun i => z i) p) :=
    p.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℂ))
  apply IntegrableOn.mono_set _ ball_subset_closedBall
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  exact (hp.mul (by fun_prop)).continuousOn

/-- The exact centered weighted mean of any finite holomorphic polynomial. -/
theorem integral_polynomial_weight (p : MvPolynomial (Fin 2) ℂ) (m : ℕ) :
    (∫ z : TwoComplex in ball 0 1, MvPolynomial.eval (fun i => z i) p *
      (((1-‖z‖^2)^m : ℝ) : ℂ)) =
    MvPolynomial.eval (fun _ => (0:ℂ)) p *
      ((Real.pi^2 / (((m:ℝ)+1)*(m+2)) : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul]
    rw [integral_add (integrableOn_polynomial_weight p m)
      (integrableOn_polynomial_weight q m), hp, hq]
    simp only [← add_mul]
  | monomial d c =>
    have hprod (z : Fin 2 → ℂ) : d.prod (fun i k => z i ^ k) = z 0 ^ d 0 * z 1 ^ d 1 := by
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (z i)), Fin.prod_univ_two]
    simp only [MvPolynomial.eval_monomial, hprod]
    have heq : (fun z : TwoComplex => c * (z 0 ^ d 0 * z 1 ^ d 1) *
        (((1-‖z‖^2)^m : ℝ) : ℂ)) = (fun z => c * holomorphicMonomial (d 0) (d 1) m z) := by
      funext z
      unfold holomorphicMonomial
      ring
    rw [heq, integral_const_mul, integral_holomorphicMonomial]
    by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0 <;> simp [h0, h1]


end CVQKD.Resolution
