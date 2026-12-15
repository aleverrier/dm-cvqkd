import CVQKD.Discrete.Moment.Majorant
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
include hΛ hn

theorem weighted_row (y : Outcome n) (u : CanonicalCopy n) :
    ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
      ENNReal.ofReal (‖adjoint (bobAmplitude n Λ y) u‖^2) =
        ENNReal.ofReal (inner ℂ u (operator (bobDensity n Λ y) u)).re := by
  rw [bobDensity_eq_density_smul_conditional n hn Λ hΛ,map_smul,smul_apply,
    ← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    bobAmplitude_density hΛ n y,comp_apply,← adjoint_inner_left]
  rw [show (inner ℂ (adjoint (bobAmplitude n Λ y) u) (adjoint (bobAmplitude n Λ y) u)).re = _
      from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm,
    ENNReal.ofReal_mul (gaussianDensity_nonneg n
      (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) _)]

theorem average_rows [Countable I] (p : I → ℝ) (u : I → CanonicalCopy n)
    (hu : Orthonormal ℂ u) (he : ∀ i, operator (eveMarginal n Λ) (u i) = (p i:ℂ) • u i)
    (D : I → ℝ≥0∞) (C : ℝ≥0∞) :
    (∫⁻ y : Outcome n, ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
        ((∑' i, D i * ENNReal.ofReal (‖adjoint (bobAmplitude n Λ y) (u i)‖^2)) + C)) =
      (∑' i, D i * ENNReal.ofReal (p i)) + C := by
  have hb : 0 < bobVariance Λ := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hi := bobDensity_integrable n hn Λ hΛ
  have hp : ∀ᵐ y ∂volume, Positive (bobDensity n Λ y) := Eventually.of_forall (bobDensity_positive n hn Λ hΛ)
  have hg := (integrable_gaussianDensity n hb).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h1 : (∫⁻ y, ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianDensity n hb)
      (Eventually.of_forall (gaussianDensity_nonneg n hb)),integral_gaussianDensity n hb,
      ENNReal.ofReal_one]
  have hm (i : I) := (integrable_diagonal hi (u i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  simp_rw [mul_add,← ENNReal.tsum_mul_left,mul_left_comm (ENNReal.ofReal
    (gaussianDensity n (bobVariance Λ) _)) (D _),weighted_row hΛ hn]
  rw [lintegral_add_right' _ (hg.mul_const C),lintegral_mul_const'' C hg,h1,one_mul,
    lintegral_tsum (fun i => (hm i).const_mul (D i))]
  refine congrArg (· + C) (tsum_congr fun i => ?_)
  rw [lintegral_const_mul'' (D i) (hm i),← ofReal_integral_eq_lintegral_ofReal
    (integrable_diagonal hi (u i)) (hp.mono fun _ h => positive_diagonal_nonneg h _),
    ← ambientIntegral_diagonal hi,← densityIntegral_operator hi hp,bobDensity_average,
    he,inner_smul_right,inner_self_eq_norm_sq_to_K,hu.1]
  simp

end CVQKD.Discrete
