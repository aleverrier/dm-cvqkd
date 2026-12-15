import CVQKD.VirtualSymmetry.GaussianLaw
import CVQKD.TraceClass.TraceNormBlocks
import CVQKD.TraceClass.PositiveIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Controlled changes of both continuous honest records, with exact classical
flag blocks. Reference blocks may be correlated with the Gaussian component
and have arbitrary subnormalized masses. No block trace is divided out. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def flaggedField {Z : Type*} (f : J → Z → HermitianTC E) (z : Z) :
    HermitianTC (Blocks J E) := diagonalAssembly (fun j => f j z)

/-- Density pushforward when the j-th record pair is sent through U_j⁻¹.
The density is evaluated at U_j z, with both X and Y retained. -/
def undoFlag (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E) (z : Outcome n × Outcome n) :
    HermitianTC (Blocks J E) := diagonalAssembly (fun j => f j (recordAction n (U j) z))

@[simp] theorem flaggedField_norm {Z : Type*} (f : J → Z → HermitianTC E) (z : Z) :
    ‖flaggedField f z‖ = ∑ j, ‖f j z‖ := diagonalAssembly_norm _

@[simp] theorem undoFlag_norm (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E) (z : Outcome n × Outcome n) :
    ‖undoFlag n U f z‖ = ∑ j, ‖f j (recordAction n (U j) z)‖ := diagonalAssembly_norm _

@[simp] theorem flaggedField_sub {Z : Type*} (f g : J → Z → HermitianTC E) (z : Z) :
    flaggedField (fun j z => f j z - g j z) z = flaggedField f z - flaggedField g z :=
  diagonalAssembly_sub _ _

@[simp] theorem undoFlag_sub (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E) (z : Outcome n × Outcome n) :
    undoFlag n U (fun j z => f j z - g j z) z = undoFlag n U f z - undoFlag n U g z :=
  diagonalAssembly_sub _ _

theorem aestronglyMeasurable_undoFlag (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, AEStronglyMeasurable (f j) (volume.prod volume)) :
    AEStronglyMeasurable (undoFlag n U f) (volume.prod volume) := by
  unfold undoFlag diagonalAssembly
  apply Finset.univ.aestronglyMeasurable_fun_sum
  intro j _
  have h := (sandwichCLM (TraceClass.insert j)).continuous.comp_aestronglyMeasurable
    ((hf j).comp_measurePreserving (recordAction_measurePreserving n (U j)))
  have he : (fun z => sandwichCLM (TraceClass.insert j) (f j (recordAction n (U j) z))) =
      (fun z => sandwichMap (TraceClass.insert j) (f j (recordAction n (U j) z))) := rfl
  simp only [Function.comp_apply] at h
  rw [he] at h
  exact h

theorem undoFlag_positive_ae (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, ∀ᵐ z ∂volume.prod volume, Positive (f j z)) :
    ∀ᵐ z ∂volume.prod volume, Positive (undoFlag n U f z) := by
  have hj : ∀ j, ∀ᵐ z ∂volume.prod volume, Positive (f j (recordAction n (U j) z)) :=
    fun j => (recordAction_measurePreserving n (U j)).quasiMeasurePreserving.ae (hf j)
  filter_upwards [ae_all_iff.mpr hj] with z hz
  exact diagonalAssembly_positive _ hz

theorem integrable_undoFlag_norm (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, Integrable (fun z => ‖f j z‖) (volume.prod volume)) :
    Integrable (fun z => ‖undoFlag n U f z‖) (volume.prod volume) := by
  simp only [undoFlag_norm]
  apply integrable_finsetSum
  intro j _
  exact (recordAction_measurePreserving n (U j)).integrable_comp_of_integrable (hf j)

theorem integral_undoFlag_norm (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, Integrable (fun z => ‖f j z‖) (volume.prod volume)) :
    (∫ z, ‖undoFlag n U f z‖ ∂volume.prod volume) =
      ∑ j, ∫ z, ‖f j z‖ ∂volume.prod volume := by
  simp only [undoFlag_norm]
  have hj (j : J) : Integrable (fun z => ‖f j (recordAction n (U j) z)‖)
      (volume.prod volume) :=
    (recordAction_measurePreserving n (U j)).integrable_comp_of_integrable (hf j)
  rw [integral_finsetSum Finset.univ (fun j _ => hj j)]
  apply Finset.sum_congr rfl
  intro j _
  exact (recordAction_measurePreserving n (U j)).integral_comp' (fun z => ‖f j z‖)

theorem integral_flaggedField_norm {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f : J → Z → HermitianTC E) (hf : ∀ j, Integrable (fun z => ‖f j z‖) μ) :
    (∫ z, ‖flaggedField f z‖ ∂μ) = ∑ j, ∫ z, ‖f j z‖ ∂μ := by
  simp only [flaggedField_norm]
  exact integral_finsetSum _ (fun j _ => hf j)

@[simp] theorem flaggedField_trace {Z : Type*} (f : J → Z → HermitianTC E) (z : Z) :
    realTrace (flaggedField f z) = ∑ j, realTrace (f j z) := diagonalAssembly_trace _

@[simp] theorem undoFlag_trace (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E) (z : Outcome n × Outcome n) :
    realTrace (undoFlag n U f z) = ∑ j, realTrace (f j (recordAction n (U j) z)) :=
  diagonalAssembly_trace _

theorem integral_undoFlag_trace (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, Integrable (fun z => realTrace (f j z)) (volume.prod volume)) :
    (∫ z, realTrace (undoFlag n U f z) ∂volume.prod volume) =
      ∫ z, realTrace (flaggedField f z) ∂volume.prod volume := by
  simp only [undoFlag_trace, flaggedField_trace]
  have hj (j : J) : Integrable (fun z => realTrace (f j (recordAction n (U j) z)))
      (volume.prod volume) :=
    (recordAction_measurePreserving n (U j)).integrable_comp_of_integrable (hf j)
  rw [integral_finsetSum Finset.univ (fun j _ => hj j),
    integral_finsetSum Finset.univ (fun j _ => hf j)]
  apply Finset.sum_congr rfl
  intro j _
  exact (recordAction_measurePreserving n (U j)).integral_comp' (fun z => realTrace (f j z))

theorem integral_discarded_undoFlag_trace (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, Integrable (fun z => realTrace (f j z)) (volume.prod volume)) :
    (∫ z, realTrace (discardFlag (undoFlag n U f z)) ∂volume.prod volume) =
      ∫ z, realTrace (flaggedField f z) ∂volume.prod volume := by
  simp only [discardFlag_trace]
  exact integral_undoFlag_trace n U f hf

/-- Changing X on each flag preserves the actual continuous Y marginal;
the target may be the complete ambient bounded-operator space. -/
theorem integral_recordAction_first {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n)
    (f : Outcome n × Outcome n → B) (y : Outcome n) :
    (∫ x, f (recordAction n U (x,y)) ∂volume) =
      ∫ x, f (x, outcomeAction n U y) ∂volume := by
  exact (outcomeAction_measurePreserving n U).integral_comp
    (outcomeAction n U).toHomeomorph.measurableEmbedding
      (fun x => f (x, outcomeAction n U y))

/-- The same X-marginal change of variables for the actual density-integral
representative. Its ambient operator identity is exact on every fiber. -/
theorem densityIntegral_recordAction_first (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n)
    (f : Outcome n × Outcome n → HermitianTC E) (y : Outcome n) :
    densityIntegral (fun x => f (recordAction n U (x,y))) volume =
      densityIntegral (fun x => f (x, outcomeAction n U y)) volume := by
  have h : ambientIntegral (fun x => f (recordAction n U (x,y))) volume =
      ambientIntegral (fun x => f (x, outcomeAction n U y)) volume :=
    integral_recordAction_first n U (fun z => operator (f z)) y
  simp only [densityIntegral, h]

/-- Exact preservation of the integrated UNHALVED trace norm, with X and Y
both present. The finite flag contributes no coefficient. -/
theorem undoFlag_error_integral (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E)
    (hfg : ∀ j, Integrable (fun z => ‖f j z - g j z‖) (volume.prod volume)) :
    (∫ z, ‖undoFlag n U f z - undoFlag n U g z‖ ∂volume.prod volume) =
      ∫ z, ‖flaggedField f z - flaggedField g z‖ ∂volume.prod volume := by
  simp_rw [← undoFlag_sub, ← flaggedField_sub]
  rw [integral_undoFlag_norm n U _ hfg, integral_flaggedField_norm _ _ hfg]

theorem integrable_undoFlag_error (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E)
    (hfg : ∀ j, Integrable (fun z => ‖f j z - g j z‖) (volume.prod volume)) :
    Integrable (fun z => ‖undoFlag n U f z - undoFlag n U g z‖) (volume.prod volume) := by
  simp_rw [← undoFlag_sub]
  exact integrable_undoFlag_norm n U _ hfg

theorem discardFlag_error_le (T S : HermitianTC (Blocks J E)) :
    ‖discardFlag T - discardFlag S‖ ≤ ‖T - S‖ := by
  rw [← map_sub]
  exact discardFlag_norm_le _

theorem discarded_undoFlag_error_integrable (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, AEStronglyMeasurable (f j) (volume.prod volume))
    (hg : ∀ j, AEStronglyMeasurable (g j) (volume.prod volume))
    (hfg : ∀ j, Integrable (fun z => ‖f j z - g j z‖) (volume.prod volume)) :
    Integrable (fun z => ‖discardFlag (undoFlag n U f z) - discardFlag (undoFlag n U g z)‖)
      (volume.prod volume) := by
  apply (integrable_undoFlag_error n U f g hfg).mono'
  · exact ((discardFlagCLM.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_undoFlag n U f hf)).sub
      (discardFlagCLM.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_undoFlag n U g hg))).norm
  · exact Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        discardFlag_error_le (undoFlag n U f z) (undoFlag n U g z))

/-- Discarding after undoing contracts the same full-record integrated error. -/
theorem discarded_undoFlag_error_le (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, AEStronglyMeasurable (f j) (volume.prod volume))
    (hg : ∀ j, AEStronglyMeasurable (g j) (volume.prod volume))
    (hfg : ∀ j, Integrable (fun z => ‖f j z - g j z‖) (volume.prod volume)) :
    (∫ z, ‖discardFlag (undoFlag n U f z) - discardFlag (undoFlag n U g z)‖
      ∂volume.prod volume) ≤
      ∫ z, ‖flaggedField f z - flaggedField g z‖ ∂volume.prod volume := by
  rw [← undoFlag_error_integral n U f g hfg]
  apply integral_mono (discarded_undoFlag_error_integrable n U f g hf hg hfg)
    (integrable_undoFlag_error n U f g hfg)
  intro z
  exact discardFlag_error_le _ _

/-- Apply the controlled change directly to an actual classical-flag operator
field by extracting its diagonal blocks. -/
def undoClassicalFlag (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (F : Outcome n × Outcome n → HermitianTC (Blocks J E)) :
    Outcome n × Outcome n → HermitianTC (Blocks J E) :=
  undoFlag n U (fun j z => diagonalBlock j (F z))

theorem integrable_diagonalBlock_error {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (F G : Z → HermitianTC (Blocks J E))
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    (hFG : Integrable (fun z => ‖F z - G z‖) μ) (j : J) :
    Integrable (fun z => ‖diagonalBlock j (F z) - diagonalBlock j (G z)‖) μ := by
  apply hFG.mono'
  · exact (((diagonalBlock j).continuous.comp_aestronglyMeasurable hF).sub
      ((diagonalBlock j).continuous.comp_aestronglyMeasurable hG)).norm
  · exact Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        diagonalBlock_norm_sub_le j (F z) (G z))

theorem aestronglyMeasurable_undoClassicalFlag (n : ℕ)
    (U : J → CVQKD.Invariant.ModeUnitary n)
    (F : Outcome n × Outcome n → HermitianTC (Blocks J E))
    (hF : AEStronglyMeasurable F (volume.prod volume)) :
    AEStronglyMeasurable (undoClassicalFlag n U F) (volume.prod volume) :=
  aestronglyMeasurable_undoFlag n U _
    (fun j => (diagonalBlock j).continuous.comp_aestronglyMeasurable hF)

/-- Complete norm preservation for actual classical-flag densities. The
individual-block integrability is derived from the full error field. -/
theorem undoClassicalFlag_error_integral (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (F G : Outcome n × Outcome n → HermitianTC (Blocks J E))
    (hF : AEStronglyMeasurable F (volume.prod volume))
    (hG : AEStronglyMeasurable G (volume.prod volume))
    (hFG : Integrable (fun z => ‖F z - G z‖) (volume.prod volume))
    (hcF : ∀ᵐ z ∂volume.prod volume, FlagDiagonal (toTC (F z)))
    (hcG : ∀ᵐ z ∂volume.prod volume, FlagDiagonal (toTC (G z))) :
    (∫ z, ‖undoClassicalFlag n U F z - undoClassicalFlag n U G z‖ ∂volume.prod volume) =
      ∫ z, ‖F z - G z‖ ∂volume.prod volume := by
  simp only [undoClassicalFlag]
  rw [undoFlag_error_integral n U _ _ (integrable_diagonalBlock_error _ F G hF hG hFG)]
  apply integral_congr_ae
  filter_upwards [hcF, hcG] with z hzF hzG
  change ‖diagonalAssembly (fun j => diagonalBlock j (F z)) -
    diagonalAssembly (fun j => diagonalBlock j (G z))‖ = _
  rw [diagonalAssembly_of_flagDiagonal _ hzF, diagonalAssembly_of_flagDiagonal _ hzG]

theorem discarded_undoClassicalFlag_error_le (n : ℕ)
    (U : J → CVQKD.Invariant.ModeUnitary n)
    (F G : Outcome n × Outcome n → HermitianTC (Blocks J E))
    (hF : AEStronglyMeasurable F (volume.prod volume))
    (hG : AEStronglyMeasurable G (volume.prod volume))
    (hFG : Integrable (fun z => ‖F z - G z‖) (volume.prod volume))
    (hcF : ∀ᵐ z ∂volume.prod volume, FlagDiagonal (toTC (F z)))
    (hcG : ∀ᵐ z ∂volume.prod volume, FlagDiagonal (toTC (G z))) :
    (∫ z, ‖discardFlag (undoClassicalFlag n U F z) - discardFlag (undoClassicalFlag n U G z)‖
      ∂volume.prod volume) ≤ ∫ z, ‖F z - G z‖ ∂volume.prod volume := by
  have h := discarded_undoFlag_error_le n U (fun j z => diagonalBlock j (F z))
    (fun j z => diagonalBlock j (G z))
    (fun j => (diagonalBlock j).continuous.comp_aestronglyMeasurable hF)
    (fun j => (diagonalBlock j).continuous.comp_aestronglyMeasurable hG)
    (integrable_diagonalBlock_error _ F G hF hG hFG)
  apply h.trans_eq
  apply integral_congr_ae
  filter_upwards [hcF, hcG] with z hzF hzG
  change ‖diagonalAssembly (fun j => diagonalBlock j (F z)) -
    diagonalAssembly (fun j => diagonalBlock j (G z))‖ = _
  rw [diagonalAssembly_of_flagDiagonal _ hzF, diagonalAssembly_of_flagDiagonal _ hzG]

/-- The exactly rotated classical field. Its relation to physical measurement
is supplied by the separately proved optical covariance theorem. -/
def rotatedFlagField (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n) (p : J → ℝ)
    (f : Outcome n × Outcome n → HermitianTC E) (j : J) (z : Outcome n × Outcome n) :
    HermitianTC E := p j • f ((recordAction n (U j)).symm z)

@[simp] theorem undoFlag_rotated (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n) (p : J → ℝ)
    (f : Outcome n × Outcome n → HermitianTC E) (z : Outcome n × Outcome n) :
    undoFlag n U (rotatedFlagField n U p f) z = diagonalAssembly (fun j => p j • f z) := by
  simp only [undoFlag, rotatedFlagField, MeasurableEquiv.symm_apply_apply]

theorem discard_undoFlag_rotated (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (p : J → ℝ) (hp : ∑ j, p j = 1) (f : Outcome n × Outcome n → HermitianTC E)
    (z : Outcome n × Outcome n) :
    discardFlag (undoFlag n U (rotatedFlagField n U p f) z) = f z := by
  rw [undoFlag_rotated, discardFlag_diagonalAssembly, ← Finset.sum_smul, hp, one_smul]

/-- Reference flag blocks are summed as subnormalized operators. Their
component-dependent masses need not equal the actual ensemble weights. -/
def referenceWithoutFlag {L : Type*} (η : L → J → HermitianTC E) (l : L) : HermitianTC E :=
  ∑ j, η l j

omit [CompleteSpace E] in
theorem referenceWithoutFlag_positive {L : Type*} (η : L → J → HermitianTC E)
    (l : L) (hη : ∀ j, Positive (η l j)) : Positive (referenceWithoutFlag η l) := by
  change Positive (∑ j, η l j)
  unfold Positive
  rw [map_sum]
  exact ContinuousLinearMap.isPositive_sum Finset.univ (fun j _ => hη j)

theorem referenceWithoutFlag_trace {L : Type*} (η : L → J → HermitianTC E)
    (l : L) (hη : ∑ j, realTrace (η l j) = 1) : realTrace (referenceWithoutFlag η l) = 1 := by
  simpa only [referenceWithoutFlag, map_sum] using hη

theorem aestronglyMeasurable_referenceWithoutFlag {L : Type*} [MeasurableSpace L]
    (μ : Measure L) (η : L → J → HermitianTC E)
    (hη : ∀ j, AEStronglyMeasurable (fun l => η l j) μ) :
    AEStronglyMeasurable (referenceWithoutFlag η) μ :=
  Finset.univ.aestronglyMeasurable_fun_sum (fun j _ => hη j)

/-- Each isotropic Y Gaussian survives its own controlled rotation, regardless
of the trace or component dependence of the accompanying flag block. -/
theorem undo_gaussian_reference (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (s : ℝ) (η : J → HermitianTC E) (y : Outcome n) :
    diagonalAssembly (fun j => gaussianDensity n s (outcomeAction n (U j) y) • η j) =
      diagonalAssembly (fun j => gaussianDensity n s y • η j) := by
  simp only [gaussianDensity_outcomeAction]

theorem discard_undo_gaussian_reference (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (s : ℝ) (η : J → HermitianTC E) (y : Outcome n) :
    discardFlag (diagonalAssembly (fun j => gaussianDensity n s (outcomeAction n (U j) y) • η j)) =
      gaussianDensity n s y • ∑ j, η j := by
  rw [undo_gaussian_reference, discardFlag_diagonalAssembly, Finset.smul_sum]

end CVQKD.VirtualSymmetry
