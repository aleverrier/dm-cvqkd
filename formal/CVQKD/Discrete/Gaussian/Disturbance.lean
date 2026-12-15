import CVQKD.Discrete.Gaussian.Input
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
  (hn : 0 < n) {R : ℝ} (hR : 0 < R)
include hΛ hn hR

/-- Support of the normalized, conditional Gaussian amplitude follows
from the actual subnormalized Bob density averaged over ordinary volume. -/
theorem bobAmplitude_support {I : Type*} [Countable I] (u : I → CanonicalCopy n) :
    ∀ᵐ y ∂volume, ∀ i, (R • operator (eveMarginal n Λ)) (u i) = 0 →
      ∀ v, inner ℂ (u i) (bobAmplitude n Λ y v) = 0 := by
  let ψ := fun y => normalizedFiniteCopyBobVector n Λ y
  let c := fun y => (Real.sqrt (gaussianDensity n (bobVariance Λ) y) : ℂ)
  have hc (y : Outcome n) : 0 < gaussianDensity n (bobVariance Λ) y :=
    gaussianDensity_strictPositive n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  let B := fun y => amplitude (c y • ψ y)
  have hd (y : Outcome n) : operator (bobDensity n Λ y) = B y ∘L adjoint (B y) := by
    have hc' : ‖c y‖^2 = gaussianDensity n (bobVariance Λ) y := by
      unfold c
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hc y).le]
    unfold B ψ
    rw [← amplitude_density,pureEveMarginal_smul,hc',normalizedFiniteCopyBobVector_eveMarginal n Λ hΛ,
      bobDensity_eq_density_smul_conditional n hn Λ hΛ]
  have hs := marginal_support B (bobDensity_integrable n hn Λ hΛ)
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ)) (Eventually.of_forall hd) hR u
  filter_upwards [hs] with y hy
  intro i hi v
  have haz : adjoint (B y) (u i) = 0 := by
    apply ext_inner_right ℂ
    intro w
    rw [adjoint_inner_left,inner_zero_left]
    exact hy i hi w
  have ha : adjoint (bobAmplitude n Λ y) (u i) = 0 := by
    ext d
    have hz := congrArg (fun x : Space (Fin n) => x d) haz
    have hc' : c y ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hc y)).ne'
    simp only [B,amplitude_adjoint,lp.coeFn_smul,Pi.smul_apply,inner_smul_left,
      lp.coeFn_zero,Pi.zero_apply,mul_eq_zero,map_eq_zero,hc',false_or] at hz
    rw [bobAmplitude,amplitude_adjoint]
    exact hz
  rw [← adjoint_inner_left,ha,inner_zero_left]

theorem bobFilter_disturbance {I J : Type*} [Countable I]
    (u : HilbertBasis I ℂ (CanonicalCopy n))
    (v : Outcome n → HilbertBasis J ℂ (Space (Fin n)))
    (s : I → ℝ) (t : Outcome n → J → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ᵐ y ∂volume, ∀ j, 0 ≤ t y j)
    (hu : ∀ i, (R • operator (eveMarginal n Λ)) (u i) = (s i:ℂ) • u i)
    (hv : ∀ᵐ y ∂volume, ∀ j, adjoint (bobAmplitude n Λ y) (bobAmplitude n Λ y (v y j)) =
      (t y j:ℂ) • v y j) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (∫⁻ y, ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
      ∑' j, ENNReal.ofReal (‖(bobFilter hn hΛ hR y - bobAmplitude n Λ y) (v y j)‖^2) ∂volume) ≤
    ∫⁻ y, ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
      ∑' j, ∑' i, ENNReal.ofReal ((t y j/s i)^x *
        ‖inner ℂ (u i) (bobAmplitude n Λ y (v y j))‖^2) ∂volume := by
  apply lintegral_mono_ae
  filter_upwards [ht,hv,bobAmplitude_support hΛ hn hR u] with y ht' hv' hsup
  refine mul_le_mul' le_rfl ?_
  refine joint_disturbance (scaled_marginal_positive hΛ hn hR) (bobAmplitude n Λ y)
    u (v y) s (t y) hs ht' hu hv' ?_ hx hx'
  intro i hsi j
  exact hsup i (by rw [hu,hsi,Complex.ofReal_zero,zero_smul]) (v y j)

end CVQKD.Discrete
