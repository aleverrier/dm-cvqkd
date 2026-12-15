import CVQKD.Discrete.Protocol.Bessel
import CVQKD.Resolution.FiniteResolution
import CVQKD.Operator.Ambient
import CVQKD.Components.OpticalRegrouping
import CVQKD.Components.OpticalTotality

/-! Full-ball Bessel bound for every ambient vector, via projections
and Fatou. The resolution normalization is the project's manuscriptMeasure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution
  CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

theorem ball_ae (n : ℕ) : ∀ᵐ X ∂manuscriptMeasure n, X ∈ matrixBall :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_matrixBall)

theorem finite_bessel {n : ℕ} (hn : 4 ≤ n) (K : ℕ) (v : PhysicalSpace n) :
    (∫⁻ X, ENNReal.ofReal (‖inner ℂ v (normalizedCutoff n K X)‖ ^ 2)
      ∂manuscriptMeasure n) ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
  let P := pairCutoff n K
  let w := P.starProjection v
  have hw : w ∈ pairCutoff n K := P.starProjection_apply_mem v
  obtain ⟨hi, he⟩ := finiteProjectedResolution n hn K w w hw hw
  have heq : (fun X => inner ℂ w (normalizedCutoff n K X) * inner ℂ (normalizedCutoff n K X) w) =
      fun X => ((‖inner ℂ v (normalizedCutoff n K X)‖ ^ 2 : ℝ) : ℂ) := by
    funext X
    have hc : inner ℂ w (normalizedCutoff n K X) = inner ℂ v (normalizedCutoff n K X) := by
      rw [show w = P.starProjection v by rfl, P.inner_starProjection_left_eq_right,
        P.starProjection_eq_self_iff.mpr (normalizedCutoff_mem_pairCutoff n K X)]
    rw [← inner_conj_symm (normalizedCutoff n K X) w, hc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [heq] at hi he
  rw [integral_complex_ofReal] at he
  have hh := congrArg Complex.re he
  rw [Complex.ofReal_re] at hh
  have hw' : (inner ℂ w w).re = ‖w‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  rw [hw'] at hh
  have hr : Integrable (fun X => ‖inner ℂ v (normalizedCutoff n K X)‖ ^ 2)
      (manuscriptMeasure n) := hi.re
  rw [← ofReal_integral_eq_lintegral_ofReal hr (Eventually.of_forall fun _ => sq_nonneg _), hh]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (P.norm_starProjection_apply_le v) 2)

theorem coherent_measurable_ae {n : ℕ} (hn : 0 < n) {A : Type*} [MeasurableSpace A]
    {μ : Measure A} (f : A → ParameterMatrix) (hf : Measurable f)
    (hb : ∀ᵐ X ∂μ, f X ∈ matrixBall) :
    AEStronglyMeasurable (fun X => normalizedCoherent n (f X)) μ := by
  apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun K X => normalizedCutoff n K (f X))
  · intro K
    have hc : Continuous (normalizedCutoff n K) := by unfold normalizedCutoff; fun_prop
    exact (hc.stronglyMeasurable.comp_measurable hf).aestronglyMeasurable
  · exact hb.mono (fun X hX => tendsto_normalizedCutoff n hn _ hX)

theorem ambient_bessel {n : ℕ} (hn : 4 ≤ n) (v : PhysicalSpace n) :
    Integrable (fun X => ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2) (manuscriptMeasure n) ∧
    (∫ X, ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2 ∂manuscriptMeasure n) ≤ ‖v‖ ^ 2 := by
  have hn0 : 0 < n := by omega
  let f (K : ℕ) (X : ParameterMatrix) := ENNReal.ofReal (‖inner ℂ v (normalizedCutoff n K X)‖ ^ 2)
  let g (X : ParameterMatrix) := ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2
  have hf (K : ℕ) : Measurable (f K) := by
    have hc : Continuous (normalizedCutoff n K) := by unfold normalizedCutoff; fun_prop
    exact ((continuous_const.inner hc).norm.pow 2).measurable.ennreal_ofReal
  have hl : (∫⁻ X, ENNReal.ofReal (g X) ∂manuscriptMeasure n) ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
    refine le_trans (le_of_eq ?_) ((lintegral_liminf_le (μ := manuscriptMeasure n) (u := atTop)
      hf).trans (liminf_le_of_frequently_le' (Eventually.frequently
        (Eventually.of_forall (fun K => finite_bessel hn K v)))))
    apply lintegral_congr_ae
    filter_upwards [ball_ae n] with X hX
    have ht : Tendsto (fun K => f K X) atTop (𝓝 (ENNReal.ofReal (g X))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((tendsto_const_nhds.inner (tendsto_normalizedCutoff n hn0 X hX)).norm).pow 2)
    exact ht.liminf_eq.symm
  have hg : AEStronglyMeasurable g (manuscriptMeasure n) :=
    (aestronglyMeasurable_const.inner
      (coherent_measurable_ae hn0 id measurable_id (ball_ae n))).norm.pow 2
  have hnn : 0 ≤ᵐ[manuscriptMeasure n] g := Eventually.of_forall (fun _ => sq_nonneg _)
  have hi : Integrable g (manuscriptMeasure n) :=
    ⟨hg, (hasFiniteIntegral_iff_ofReal hnn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hl
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hl⟩

end CVQKD.Discrete
