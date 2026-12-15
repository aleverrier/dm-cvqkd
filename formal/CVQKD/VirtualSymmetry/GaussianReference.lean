import CVQKD.VirtualSymmetry.GaussianLaw
import CVQKD.TraceClass.FiniteImageIntegral

/-! Normalized Gaussian operator references transported from the fixed finite
canonical input to arbitrary separable Eve. All target integrals are the
ambient positive density integrals; completeness is used only at the finite
source. The source operator span is finite, with no restriction on output rank. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {L I E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

abbrev FiniteReference := HermitianTC (EuclideanSpace ℂ I)

instance : CompleteSpace (FiniteReference (I := I)) := FiniteDimensional.complete ℝ _

def finiteGaussianReference (n : ℕ) (s : L → ℝ) (σ : L → FiniteReference (I := I))
    (μ : Measure L) (y : Outcome n) : FiniteReference (I := I) :=
  ∫ l, gaussianDensity n (s l) y • σ l ∂μ

omit [DecidableEq I] in
theorem gaussian_reference_joint_integrable (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    Integrable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2 • σ p.1)
      (μ.prod volume) := by
  apply (integrable_gaussianDensity_joint n hs hs0).mono'
    ((measurable_gaussianDensity_comp n hs).aestronglyMeasurable.smul hσ.comp_fst)
  filter_upwards [quasiMeasurePreserving_fst.ae hs0,
    quasiMeasurePreserving_fst.ae hσ0, quasiMeasurePreserving_fst.ae hσ1] with p hp h0 h1
  change ‖gaussianDensity n (s p.1) p.2 • σ p.1‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianDensity_nonneg n hp _),
    show ‖σ p.1‖ = realTrace (σ p.1) from Positive.traceNorm_eq h0, h1, mul_one]

omit [IsProbabilityMeasure μ] [DecidableEq I] in
theorem gaussian_reference_joint_positive (n : ℕ) {s : L → ℝ}
    (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) :
    ∀ᵐ p ∂μ.prod (volume : Measure (Outcome n)),
      Positive (gaussianDensity n (s p.1) p.2 • σ p.1) := by
  filter_upwards [quasiMeasurePreserving_fst.ae hs0,
    quasiMeasurePreserving_fst.ae hσ0] with p hp h0
  exact h0.smul (gaussianDensity_nonneg n hp _)

omit [IsProbabilityMeasure μ] [DecidableEq I] in
theorem gaussian_reference_joint_trace (n : ℕ) {s : L → ℝ} {σ : L → FiniteReference (I := I)}
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    ∀ᵐ p ∂μ.prod (volume : Measure (Outcome n)),
      realTrace (gaussianDensity n (s p.1) p.2 • σ p.1) = gaussianDensity n (s p.1) p.2 := by
  filter_upwards [quasiMeasurePreserving_fst.ae hσ1] with p h1
  rw [map_smul, h1, smul_eq_mul, mul_one]

omit [DecidableEq I] in
theorem finiteGaussianReference_integrable (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    Integrable (finiteGaussianReference n s σ μ) volume :=
  (gaussian_reference_joint_integrable n hs hs0 hσ hσ0 hσ1).integral_prod_right

theorem finiteGaussianReference_positive (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    ∀ᵐ y ∂volume, Positive (finiteGaussianReference n s σ μ y) := by
  have hi := gaussian_reference_joint_integrable n hs hs0 hσ hσ0 hσ1
  have hp := gaussian_reference_joint_positive n hs0 hσ0
  have hpf := Measure.ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hp)
  filter_upwards [hi.prod_left_ae, hpf] with y hiy hpy
  have he := densityIntegral_comp (ContinuousLinearMap.id ℝ (FiniteReference (I := I))) hiy hpy
  have hp' := densityIntegral_positive hiy hpy
  simp only [ContinuousLinearMap.id_apply] at he
  rw [he] at hp'
  exact hp'

theorem finiteGaussianReference_trace (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → FiniteReference (I := I)} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    (∫ y, realTrace (finiteGaussianReference n s σ μ y) ∂volume) = 1 := by
  have hi := gaussian_reference_joint_integrable n hs hs0 hσ hσ0 hσ1
  have ht := gaussian_reference_joint_trace (s := s) (σ := σ) n hσ1
  have htf := Measure.ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae ht)
  calc
    _ = ∫ y : Outcome n, ∫ l, gaussianDensity n (s l) y ∂μ ∂volume := by
      apply integral_congr_ae
      filter_upwards [hi.prod_left_ae, htf] with y hiy hty
      change traceCLM (∫ l, gaussianDensity n (s l) y • σ l ∂μ) = _
      rw [← (traceCLM (H := EuclideanSpace ℂ I)).integral_comp_comm hiy]
      exact integral_congr_ae hty
    _ = 1 := integral_gaussianDensity_mixture n hs hs0

omit [DecidableEq I] in
@[simp] theorem finiteGaussianReference_invariant (n : ℕ) (s : L → ℝ)
    (σ : L → FiniteReference (I := I)) (μ : Measure L)
    (U : CVQKD.Invariant.ModeUnitary n) (y : Outcome n) :
    finiteGaussianReference n s σ μ (outcomeAction n U y) = finiteGaussianReference n s σ μ y := by
  simp only [finiteGaussianReference, gaussianDensity_outcomeAction]

end CVQKD.VirtualSymmetry
