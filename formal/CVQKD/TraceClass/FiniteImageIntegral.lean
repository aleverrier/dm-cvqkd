import CVQKD.TraceClass.PositiveIntegral
import CVQKD.TraceClass.TraceNormFinite

/-! Integration of fields obtained from complete finite input spaces by
continuous linear maps into the actual Hermitian trace class. The integral is
computed in the complete ambient operator space and identified by injectivity;
no completeness of the infinite-dimensional trace-class type is assumed.
Finite dimensionality concerns a linear span of operators, never their ranks
or the dimension of an adversarial output Hilbert space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
namespace CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X Y V H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A finite input map has a finite-dimensional range in the trace-class
vector space, with no bound on the rank of its output operators. -/
theorem finiteDimensional_image [FiniteDimensional ℝ V]
    (Φ : V →L[ℝ] HermitianTC H) : FiniteDimensional ℝ (LinearMap.range Φ.toLinearMap) :=
  LinearMap.finiteDimensional_range _

/-- The same finite span is available directly in the complete ambient
bounded-operator space. -/
theorem finiteDimensional_operatorImage [FiniteDimensional ℝ V]
    (Φ : V →L[ℝ] HermitianTC H) :
    FiniteDimensional ℝ (LinearMap.range ((operatorCLM (H := H)).comp Φ).toLinearMap) :=
  LinearMap.finiteDimensional_range _

theorem mem_operatorImage (Φ : V →L[ℝ] HermitianTC H) (v : V) :
    operator (Φ v) ∈ LinearMap.range ((operatorCLM (H := H)).comp Φ).toLinearMap :=
  ⟨v, rfl⟩

theorem finiteImage_aestronglyMeasurable (Φ : V →L[ℝ] HermitianTC H) {f : X → V}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => Φ (f x)) μ :=
  Φ.continuous.comp_aestronglyMeasurable hf

theorem finiteImage_integrable (Φ : V →L[ℝ] HermitianTC H) {f : X → V}
    (hf : Integrable f μ) : Integrable (fun x => Φ (f x)) μ := Φ.integrable_comp hf

/-- Integral interchange uses completeness of the source and of ambient
operators only. The target trace-class space need not be assumed complete. -/
theorem densityIntegral_comp [CompleteSpace V] [SeparableSpace H]
    (Φ : V →L[ℝ] HermitianTC H) {f : X → V} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (Φ (f x))) :
    densityIntegral (fun x => Φ (f x)) μ = Φ (∫ x, f x ∂μ) := by
  apply operator_injective
  rw [densityIntegral_operator (Φ.integrable_comp hf) hp]
  exact ((operatorCLM (H := H)).comp Φ).integral_comp_comm hf

section Product
variable [CompleteSpace V] [SeparableSpace H] [SFinite μ] [SFinite ν]

/-- Product fields inherit the genuine, almost-everywhere fiber integral
identity from Fubini in the complete source space. -/
theorem densityIntegral_comp_fiber_ae (Φ : V →L[ℝ] HermitianTC H)
    {f : X × Y → V} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (Φ (f p))) :
    ∀ᵐ x ∂μ, densityIntegral (fun y => Φ (f (x, y))) ν = Φ (∫ y, f (x, y) ∂ν) := by
  filter_upwards [hf.prod_right_ae, Measure.ae_ae_of_ae_prod hp] with x hx hpx
  exact densityIntegral_comp Φ hx hpx

/-- The actual density integrals of the fibers form an integrable trace-class
field because they agree almost everywhere with the finite-input image. -/
theorem integrable_densityIntegral_comp_fiber (Φ : V →L[ℝ] HermitianTC H)
    {f : X × Y → V} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (Φ (f p))) :
    Integrable (fun x => densityIntegral (fun y => Φ (f (x, y))) ν) μ := by
  exact (Φ.integrable_comp hf.integral_prod_left).congr
    ((densityIntegral_comp_fiber_ae Φ hf hp).mono fun _ h => h.symm)

omit [CompleteSpace V] in
theorem densityIntegral_comp_fiber_positive_ae (Φ : V →L[ℝ] HermitianTC H)
    {f : X × Y → V} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (Φ (f p))) :
    ∀ᵐ x ∂μ, Positive (densityIntegral (fun y => Φ (f (x, y))) ν) := by
  filter_upwards [hf.prod_right_ae, Measure.ae_ae_of_ae_prod hp] with x hx hpx
  exact densityIntegral_positive (Φ.integrable_comp hx) hpx

/-- Fubini for a positive trace-class field with complete finite input,
including the actual density integral at both stages. -/
theorem densityIntegral_comp_fubini (Φ : V →L[ℝ] HermitianTC H)
    {f : X × Y → V} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (Φ (f p))) :
    densityIntegral (fun x => densityIntegral (fun y => Φ (f (x, y))) ν) μ =
      densityIntegral (fun p => Φ (f p)) (μ.prod ν) := by
  have he := densityIntegral_comp_fiber_ae Φ hf hp
  have hpos : ∀ᵐ x ∂μ, Positive (Φ (∫ y, f (x, y) ∂ν)) := by
    filter_upwards [he, densityIntegral_comp_fiber_positive_ae Φ hf hp] with x hx hpx
    rwa [hx] at hpx
  rw [densityIntegral_congr_ae he, densityIntegral_comp Φ hf.integral_prod_left hpos,
    densityIntegral_comp Φ hf hp, integral_prod _ hf]

end Product

section FiniteChannel
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The real trace-class map induced by an actual complex-linear positive,
trace-preserving map on finite-input trace-class operators. -/
def finitePositiveTPCLM (Φ : TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC H)
    (hΦ : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, T.val.IsPositive → trace (Φ T) = trace T) :
    HermitianMat I ℂ →L[ℝ] HermitianTC H :=
  (positiveMapCLM (liftPositive Φ hΦ) (fun _ h => liftPositive_positive Φ hΦ h)
    zero_le_one (by
      intro T hT
      change (trace (Φ (toTC T))).re ≤ 1 * (trace (toTC T)).re
      rw [ht (toTC T) hT, one_mul])).comp ofMatrixCLM

@[simp] theorem finitePositiveTPCLM_apply (Φ : TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC H)
    (hΦ : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, T.val.IsPositive → trace (Φ T) = trace T) (M : HermitianMat I ℂ) :
    finitePositiveTPCLM Φ hΦ ht M = liftPositive Φ hΦ (ofMatrix M) := rfl

theorem finitePositiveTPCLM_positive (Φ : TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC H)
    (hΦ : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, T.val.IsPositive → trace (Φ T) = trace T)
    {M : HermitianMat I ℂ} (hM : 0 ≤ M) : Positive (finitePositiveTPCLM Φ hΦ ht M) :=
  liftPositive_positive Φ hΦ (ofMatrix_positive hM)

/-- The output norm is bounded by the established matrix trace norm. -/
theorem finitePositiveTPCLM_norm_le (Φ : TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC H)
    (hΦ : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, T.val.IsPositive → trace (Φ T) = trace T) (M : HermitianMat I ℂ) :
    ‖finitePositiveTPCLM Φ hΦ ht M‖ ≤ M.mat.traceNorm := by
  have h := positiveMap_norm_le (liftPositive Φ hΦ)
    (fun _ h => liftPositive_positive Φ hΦ h) zero_le_one (by
      intro T hT
      change (trace (Φ (toTC T))).re ≤ 1 * (trace (toTC T)).re
      rw [ht (toTC T) hT, one_mul]) (ofMatrix M)
  simp only [one_mul] at h
  change ‖liftPositive Φ hΦ (ofMatrix M)‖ ≤ traceNorm (ofMatrix M) at h
  rw [ofMatrix_traceNorm] at h
  exact h

/-- Contractivity applies to arbitrary Hermitian differences in the exact
unhalved matrix trace norm. -/
theorem finitePositiveTPCLM_norm_sub_le (Φ : TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC H)
    (hΦ : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, T.val.IsPositive → trace (Φ T) = trace T) (M N : HermitianMat I ℂ) :
    ‖finitePositiveTPCLM Φ hΦ ht M - finitePositiveTPCLM Φ hΦ ht N‖ ≤
      (M.mat - N.mat).traceNorm := by
  rw [← map_sub]
  exact finitePositiveTPCLM_norm_le Φ hΦ ht (M - N)

/-- An integrable bound on the actual matrix trace norm suffices for
integrability of the full output field. -/
theorem finitePositiveTPCLM_integrable_of_traceNorm
    (Φ : TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC H)
    (hΦ : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, T.val.IsPositive → trace (Φ T) = trace T)
    {f : X → HermitianMat I ℂ} (hm : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => (f x).mat.traceNorm) μ) :
    Integrable (fun x => finitePositiveTPCLM Φ hΦ ht (f x)) μ := by
  apply hi.mono' (finiteImage_aestronglyMeasurable _ hm)
  filter_upwards with x
  exact finitePositiveTPCLM_norm_le Φ hΦ ht (f x)

/-- The finite-input channel field has the literal positive density integral
obtained by applying the channel to the complete source integral. -/
theorem densityIntegral_finitePositiveTPCLM [SeparableSpace H]
    (Φ : TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC H)
    (hΦ : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, T.val.IsPositive → trace (Φ T) = trace T)
    {f : X → HermitianMat I ℂ} (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 ≤ f x) :
    densityIntegral (fun x => finitePositiveTPCLM Φ hΦ ht (f x)) μ =
      finitePositiveTPCLM Φ hΦ ht (∫ x, f x ∂μ) :=
  densityIntegral_comp _ hf (hp.mono fun _ h => finitePositiveTPCLM_positive Φ hΦ ht h)

end FiniteChannel
end CVQKD.TraceClass.HermitianTC
