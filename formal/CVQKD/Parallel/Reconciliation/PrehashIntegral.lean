import CVQKD.TraceClass.DensityOrder
import CVQKD.TraceClass.PositiveFields
import CVQKD.TraceClass.FiniteImageIntegral
import CVQKD.TraceClass.TraceNormCharacterization

/-! Actual positive trace-class integration for the reconciliation interface.
The norm is the existing Hermitian trace norm. No completeness of the
infinite-dimensional trace-class type and no finite Eve dimension are assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- Integrating two positive density fields contracts their genuine integrated
trace-norm difference. Finite compressions are only a proof device. -/
theorem densityIntegral_sub_norm_le {f g : X → HermitianTC E}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) (hgp : ∀ᵐ x ∂μ, Positive (g x)) :
    ‖densityIntegral f μ - densityIntegral g μ‖ ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  rw [norm_eq_sSup_finiteCompressionNorms]
  apply csSup_le (finiteCompressionNorms_nonempty _)
  rintro r ⟨m, J, rfl⟩
  let : CompleteSpace (HermitianTC (EuclideanSpace ℂ (Fin m))) :=
    FiniteDimensional.complete ℝ _
  let B := J.toContinuousLinearMap.adjoint
  let Φ := sandwichCLM B
  have hfi : Integrable (fun x => Φ (f x)) μ := Φ.integrable_comp hf
  have hgi : Integrable (fun x => Φ (g x)) μ := Φ.integrable_comp hg
  have hpf : ∀ᵐ x ∂μ, Positive (Φ (f x)) :=
    hfp.mono fun _ h => sandwichMap_positive B h
  have hpg : ∀ᵐ x ∂μ, Positive (Φ (g x)) :=
    hgp.mono fun _ h => sandwichMap_positive B h
  have he (h : X → HermitianTC E) (hi : Integrable h μ)
      (hp : ∀ᵐ x ∂μ, Positive (h x)) :
      sandwichMap B (densityIntegral h μ) = ∫ x, Φ (h x) ∂μ := by
    rw [sandwich_densityIntegral B hi hp]
    exact densityIntegral_comp (ContinuousLinearMap.id ℝ _) (Φ.integrable_comp hi)
      (hp.mono fun _ h => sandwichMap_positive B h)
  change (matrixOf (sandwichMap B (densityIntegral f μ - densityIntegral g μ))).traceNorm ≤ _
  rw [matrixOf_traceNorm, map_sub, he f hf hfp, he g hg hgp,
    ← integral_sub hfi hgi]
  calc
    _ ≤ ∫ x, ‖Φ (f x) - Φ (g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x - g x‖ ∂μ := by
      apply integral_mono (hfi.sub hgi).norm (hf.sub hg).norm
      intro x
      change ‖Φ (f x) - Φ (g x)‖ ≤ ‖f x - g x‖
      rw [← map_sub]
      exact sandwichMap_contraction B (by simpa [B] using isometry_norm_le J) _

/-- A bounded measurable selection retains its original, unnormalised density. -/
def selectedDensity (a : X → ℝ) (f : X → HermitianTC E) : X → HermitianTC E :=
  fun x => a x • f x

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem selectedDensity_integrable {a : X → ℝ} {f : X → HermitianTC E}
    (ha : AEStronglyMeasurable a μ) (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x)
    (ha1 : ∀ᵐ x ∂μ, a x ≤ 1) (hf : Integrable f μ) :
    Integrable (selectedDensity a f) μ := by
  exact hf.bdd_smul 1 ha (by
    filter_upwards [ha0, ha1] with x h0 h1
    simpa only [Real.norm_of_nonneg h0] using h1)

set_option linter.unusedSectionVars false in
theorem selectedDensity_positive {a : X → ℝ} {f : X → HermitianTC E}
    (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x) (hfp : ∀ᵐ x ∂μ, Positive (f x)) :
    ∀ᵐ x ∂μ, Positive (selectedDensity a f x) := by
  filter_upwards [ha0, hfp] with x ha hf
  exact hf.smul ha

/-- Every selected marginal block is a positive suboperator of its original
block. Alice's continuous record is integrated only after the selection. -/
theorem selectedDensity_marginal_le {a : X → ℝ} {f : X → HermitianTC E}
    (ha : AEStronglyMeasurable a μ) (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x)
    (ha1 : ∀ᵐ x ∂μ, a x ≤ 1) (hf : Integrable f μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) :
    operator (densityIntegral (selectedDensity a f) μ) ≤ operator (densityIntegral f μ) := by
  apply densityIntegral_operator_mono
    (selectedDensity_integrable ha ha0 ha1 hf) hf (selectedDensity_positive ha0 hfp) hfp
  filter_upwards [ha0, ha1, hfp] with x h0 h1 hp
  rw [operator_le_iff_positive_sub]
  change Positive (f x - a x • f x)
  simpa only [sub_smul, one_smul] using hp.smul (sub_nonneg.mpr h1)

/-- Positive marginal integration is trace-norm integrable on arbitrary
continuous product records. -/
theorem densityIntegral_fiber_integrable [SFinite μ] [SFinite ν]
    {f : X × Y → HermitianTC E} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    Integrable (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  have hpp := Measure.ae_ae_of_ae_prod hp
  have hm := aestronglyMeasurable_densityIntegral_right hf.aestronglyMeasurable
    hf.prod_right_ae hpp
  apply hf.norm.integral_prod_left.mono' hm
  filter_upwards [hf.prod_right_ae, hpp] with x hx hpx
  rw [densityIntegral_norm hx hpx]

/-- Fubini for positive densities valued in the existing arbitrary-Eve trace
class. All interchanges are proved in the complete ambient operator space. -/
theorem densityIntegral_fubini [SFinite μ] [SFinite ν]
    {f : X × Y → HermitianTC E} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    densityIntegral (fun x => densityIntegral (fun y => f (x,y)) ν) μ =
      densityIntegral f (μ.prod ν) := by
  have hpp := Measure.ae_ae_of_ae_prod hp
  have hfi := densityIntegral_fiber_integrable hf hp
  have hfp : ∀ᵐ x ∂μ, Positive (densityIntegral (fun y => f (x,y)) ν) := by
    filter_upwards [hf.prod_right_ae, hpp] with x hx hpx
    exact densityIntegral_positive hx hpx
  apply operator_injective
  rw [densityIntegral_operator hfi hfp, densityIntegral_operator hf hp]
  change (∫ x, operator (densityIntegral (fun y => f (x,y)) ν) ∂μ) = _
  calc
    _ = ∫ x, ∫ y, operator (f (x,y)) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.prod_right_ae, hpp] with x hx hpx
      exact densityIntegral_operator hx hpx
    _ = _ := (integral_prod _ (ambient_integrable hf)).symm

/-- The same positive Fubini identity with the right record integrated last. -/
theorem densityIntegral_fubini_symm [SFinite μ] [SFinite ν]
    {f : X × Y → HermitianTC E} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    densityIntegral (fun y => densityIntegral (fun x => f (x,y)) μ) ν =
      densityIntegral f (μ.prod ν) := by
  have hps := measurePreserving_swap.quasiMeasurePreserving.ae hp
  have hpp := Measure.ae_ae_of_ae_prod hps
  have hfi : Integrable (fun y => densityIntegral (fun x => f (x,y)) μ) ν :=
    densityIntegral_fiber_integrable hf.swap hps
  have hfp : ∀ᵐ y ∂ν, Positive (densityIntegral (fun x => f (x,y)) μ) := by
    filter_upwards [hf.prod_left_ae, hpp] with y hy hpy
    exact densityIntegral_positive hy hpy
  apply operator_injective
  rw [densityIntegral_operator hfi hfp, densityIntegral_operator hf hp]
  change (∫ y, operator (densityIntegral (fun x => f (x,y)) μ) ∂ν) = _
  calc
    _ = ∫ y, ∫ x, operator (f (x,y)) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hf.prod_left_ae, hpp] with y hy hpy
      exact densityIntegral_operator hy hpy
    _ = _ := (integral_prod_symm _ (ambient_integrable hf)).symm

end CVQKD.Parallel.Reconciliation
