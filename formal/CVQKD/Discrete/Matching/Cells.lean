import CVQKD.Discrete.Matching.Complete
import CVQKD.Parallel.Reconciliation.PrehashActual
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete


open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]

/-- The factor π⁻ⁿ belongs to the reference measure. Putting it on the
word measure leaves ordinary Lebesgue volume for Bob. -/
def wordMeasure (n m : ℕ) : Measure (Words n m) :=
  ENNReal.ofReal ((Real.pi⁻¹)^n) • Measure.count

theorem sample_word_product (n m : ℕ) :
    sampleMeasure n m = (volume : Measure (Outcome n)).prod (wordMeasure n m) := by
  rw [wordMeasure,Measure.prod_smul_right]
  rfl

def wordMarginal (f : Sample n m → HermitianTC E) (y : Outcome n) :=
  densityIntegral (fun r => f (y,r)) (wordMeasure n m)

theorem word_cell (k : Outcome n → ℝ) (hk : Measurable k)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∀ y, k y ≤ 1)
    {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x))
    {R : Outcome n → HermitianTC E} (hi : Integrable R volume)
    (hq : ∀ᵐ y ∂volume, Positive (R y)) (A : ℝ)
    (hd : ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤ A • operator (R y)) :
    operator (densityIntegral (fun x => k x.1 • f x) (sampleMeasure n m)) ≤
      A • operator (densityIntegral (selectedDensity k R) volume) := by
  rw [sample_word_product] at hf hp ⊢
  let _ : SFinite (wordMeasure n m) := by unfold wordMeasure; infer_instance
  have hw : Integrable (fun x : Sample n m => k x.1 • f x)
      ((volume : Measure (Outcome n)).prod (wordMeasure n m)) :=
    selectedDensity_integrable (hk.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall (fun x => hk0 x.1))
      (Eventually.of_forall (fun x => hk1 x.1)) hf
  have hw' := hp.mono (fun x h => h.smul (hk0 x.1))
  have hu := selectedDensity_integrable hk.aestronglyMeasurable
    (Eventually.of_forall hk0) (Eventually.of_forall hk1) hi
  have hu' := selectedDensity_positive (Eventually.of_forall hk0) hq
  rw [densityIntegral_operator hw hw',densityIntegral_operator hu hu']
  change (∫ x, operator (k x.1 • f x) ∂(volume.prod (wordMeasure n m))) ≤
    A • ∫ y, operator (k y • R y)
  rw [integral_prod _ (ambient_integrable hw), ← integral_smul]
  apply integral_mono_ae (ambient_integrable hw).integral_prod_left
    ((ambient_integrable hu).smul A)
  filter_upwards [hf.prod_right_ae,Measure.ae_ae_of_ae_prod hp,hd] with y hy hpy hdy
  simp only [map_smul]
  rw [integral_smul]
  have hm := densityIntegral_operator hy hpy
  change operator (wordMarginal f y) = ∫ r, operator (f (y,r)) ∂wordMeasure n m at hm
  rw [← hm]
  exact (smul_le_smul_of_nonneg_left hdy (hk0 y)).trans_eq (smul_comm _ _ _)

end CVQKD.Discrete
