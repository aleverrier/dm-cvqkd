import CVQKD.Discrete.Gaussian.Amplitude
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem continuous_amplitude : Continuous
    (amplitude : EveSpace (Occupation M) E → Space M →L[ℂ] E) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  have he : amplitude x - amplitude y = amplitude (x-y) := by
    apply adjoint.injective
    rw [map_sub]
    ext u d
    simp only [sub_apply,lp.coeFn_sub,Pi.sub_apply,amplitude_adjoint,inner_sub_left]
  rw [dist_eq_norm,dist_eq_norm,he,amplitude,adjoint.norm_map,NNReal.coe_one,one_mul]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)

/-- Alice occupation columns of the normalized, conditional pure state
in the original Gaussian purification. -/
def bobAmplitude (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) :=
  amplitude (normalizedFiniteCopyBobVector n Λ y)

include hΛ in
theorem bobAmplitude_density (n : ℕ) (y : Outcome n) :
    operator (bobConditional n Λ y) = (bobAmplitude n Λ y) ∘L adjoint (bobAmplitude n Λ y) := by
  rw [← normalizedFiniteCopyBobVector_eveMarginal n Λ hΛ]
  exact amplitude_density _

include hΛ in
theorem bobAmplitude_continuous (n : ℕ) : Continuous (bobAmplitude n Λ) := by
  have hc : Continuous (conjugateFiniteCopyOutcome n) :=
    (CVQKD.Parallel.SourceReplacement.conjugationIsometry n).continuous
  have hv : Continuous (finiteCopyBobVector n Λ) :=
    (continuous_eveBra.comp (continuous_opticalCoherent.comp hc)).clm_apply continuous_const
  have hd : Continuous (fun y => Real.pi ^ n * gaussianDensity n (bobVariance Λ) y) := by
    unfold gaussianDensity
    fun_prop
  have hn : Continuous (fun y => (Real.sqrt
      (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y) : ℂ)) :=
    Complex.continuous_ofReal.comp hd.sqrt
  exact continuous_amplitude.comp ((hn.inv₀ (fun y =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (finiteCopyBobNormalization_pos n Λ hΛ y)).ne')).smul hv)

variable (hn : 0 < n) {R : ℝ} (hR : 0 < R)
include hn hΛ hR

theorem scaled_marginal_positive :
    (R • operator (eveMarginal n Λ)).IsPositive := by
  rw [← map_smul]
  exact (eveMarginal_positive n hn Λ hΛ).smul hR.le

def bobFilter (hn : 0 < n) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hR : 0 < R)
    (y : Outcome n) :=
  jointAmplitude (scaled_marginal_positive hΛ hn hR) (bobAmplitude n Λ y)

theorem bobFilter_measurable : StronglyMeasurable (bobFilter hn hΛ hR) :=
  joint_measurable (fun _ => scaled_marginal_positive hΛ hn hR) stronglyMeasurable_const
    (bobAmplitude_continuous hΛ n).stronglyMeasurable

theorem bobFilter_domination (y : Outcome n) :
    (bobFilter hn hΛ hR y) ∘L adjoint (bobFilter hn hΛ hR y) ≤
      (R/4) • operator (eveMarginal n Λ) := by
  have hd := joint_domination (scaled_marginal_positive hΛ hn hR) (bobAmplitude n Λ y)
  rw [smul_smul,show (1/4:ℝ)*R = R/4 by ring] at hd
  exact hd

end CVQKD.Discrete
