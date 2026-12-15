import CVQKD.VirtualSymmetry.FlagUndo
import CVQKD.VirtualSymmetry.GaussianReference
import CVQKD.TraceClass.DensityOrder

/-! A finite-input positive trace-preserving map followed by the literal
controlled honest-record change and flag discard. Every norm bound is derived
from positivity and trace preservation in the actual trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def controlledBranch (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E)) (j : J) :
    FiniteReference (I := I) →L[ℝ] HermitianTC E := (diagonalBlock j).comp Φ

def discardedMap (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E)) :
    FiniteReference (I := I) →L[ℝ] HermitianTC E := discardFlagCLM.comp Φ

/-- The actual recovered and controlled full-record field with only J discarded. -/
def controlledImage (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (f : Outcome n × Outcome n → FiniteReference (I := I))
    (z : Outcome n × Outcome n) : HermitianTC E :=
  discardFlag (undoClassicalFlag n U (fun z => Φ (f z)) z)

@[simp] theorem controlledBranch_apply
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E)) (j : J)
    (T : FiniteReference (I := I)) : controlledBranch Φ j T = diagonalBlock j (Φ T) := rfl

@[simp] theorem discardedMap_apply
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (T : FiniteReference (I := I)) : discardedMap Φ T = discardFlag (Φ T) := rfl

@[simp] theorem controlledImage_eq_sum (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (f : Outcome n × Outcome n → FiniteReference (I := I)) (z : Outcome n × Outcome n) :
    controlledImage n U Φ f z = ∑ j, controlledBranch Φ j (f (recordAction n (U j) z)) := by
  exact discardFlag_diagonalAssembly _

theorem controlledBranch_positive
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T)) (j : J)
    {T : FiniteReference (I := I)} (hT : Positive T) : Positive (controlledBranch Φ j T) :=
  diagonalBlock_positive j (hΦ T hT)

theorem discardedMap_positive
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {T : FiniteReference (I := I)} (hT : Positive T) : Positive (discardedMap Φ T) :=
  discardFlag_positive (hΦ T hT)

theorem discardedMap_trace
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    {T : FiniteReference (I := I)} (hT : Positive T) : realTrace (discardedMap Φ T) = realTrace T := by
  rw [discardedMap_apply, discardFlag_trace, ht T hT]

/-- Positivity and trace preservation imply the required actual trace-norm
contraction on every Hermitian input, with no separate norm hypothesis. -/
theorem positiveTP_norm_le
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T) (T : FiniteReference (I := I)) :
    ‖Φ T‖ ≤ ‖T‖ := by
  have h := positiveMap_norm_le Φ.toLinearMap hΦ zero_le_one (by
    intro S hS
    change realTrace (Φ S) ≤ 1 * realTrace S
    rw [ht S hS, one_mul]) T
  simpa only [coe_coe, one_mul] using h

theorem positiveTP_norm_sub_le
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    (T S : FiniteReference (I := I)) : ‖Φ T - Φ S‖ ≤ ‖T - S‖ := by
  rw [← map_sub]
  exact positiveTP_norm_le Φ hΦ ht (T - S)

/-- The full controlled field is integrable because each of its finitely
many output blocks is a continuous image of the finite-input field. -/
theorem controlledImage_integrable (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    {f : Outcome n × Outcome n → FiniteReference (I := I)}
    (hf : Integrable f (volume.prod volume)) : Integrable (controlledImage n U Φ f) (volume.prod volume) := by
  change Integrable (fun z => controlledImage n U Φ f z) (volume.prod volume)
  simp_rw [controlledImage_eq_sum]
  apply integrable_finsetSum
  intro j _
  exact (controlledBranch Φ j).integrable_comp
    ((recordAction_measurePreserving n (U j)).integrable_comp_of_integrable hf)

theorem controlledImage_positive (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {f : Outcome n × Outcome n → FiniteReference (I := I)}
    (hp : ∀ᵐ z ∂volume.prod volume, Positive (f z)) :
    ∀ᵐ z ∂volume.prod volume, Positive (controlledImage n U Φ f z) := by
  have h := undoFlag_positive_ae n U (fun j z => controlledBranch Φ j (f z))
    (fun j => hp.mono fun z hz => controlledBranch_positive Φ hΦ j hz)
  exact h.mono fun _ hz => discardFlag_positive hz

/-- Exact mass preservation through the channel, controlled record change,
and flag discard for every positive integrable source field. -/
theorem controlledImage_trace_integral (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    {f : Outcome n × Outcome n → FiniteReference (I := I)}
    (hf : Integrable f (volume.prod volume)) (hp : ∀ᵐ z ∂volume.prod volume, Positive (f z)) :
    (∫ z, realTrace (controlledImage n U Φ f z) ∂volume.prod volume) =
      ∫ z, realTrace (f z) ∂volume.prod volume := by
  have h := integral_discarded_undoFlag_trace n U (fun j z => controlledBranch Φ j (f z))
    (fun j => traceCLM.integrable_comp ((controlledBranch Φ j).integrable_comp hf))
  change (∫ z, realTrace (controlledImage n U Φ f z) ∂volume.prod volume) = _ at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [hp] with z hz
  rw [flaggedField_trace]
  simp only [controlledBranch_apply, ← realTrace_eq_sum_diagonalBlock, ht (f z) hz]

/-- The controlled and discarded field contracts the full honest-record
error. Classicality is imposed on the actual channel output at every input. -/
theorem controlledImage_error_integral_le (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    (hc : ∀ T, FlagDiagonal (toTC (Φ T)))
    {f g : Outcome n × Outcome n → FiniteReference (I := I)}
    (hf : Integrable f (volume.prod volume)) (hg : Integrable g (volume.prod volume)) :
    (∫ z, ‖controlledImage n U Φ f z - controlledImage n U Φ g z‖ ∂volume.prod volume) ≤
      ∫ z, ‖f z - g z‖ ∂volume.prod volume := by
  have h := discarded_undoClassicalFlag_error_le n U (fun z => Φ (f z)) (fun z => Φ (g z))
    (Φ.integrable_comp hf).aestronglyMeasurable (Φ.integrable_comp hg).aestronglyMeasurable
    ((Φ.integrable_comp hf).sub (Φ.integrable_comp hg)).norm
    (Filter.Eventually.of_forall fun z => hc (f z)) (Filter.Eventually.of_forall fun z => hc (g z))
  apply h.trans
  exact integral_mono ((Φ.integrable_comp hf).sub (Φ.integrable_comp hg)).norm
    (hf.sub hg).norm (fun z => positiveTP_norm_sub_le Φ hΦ ht (f z) (g z))

/-- The reference retains component-dependent output flag blocks. Summing
them discards J without assigning or normalizing individual block masses. -/
theorem sum_controlledBranch
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hc : ∀ T, FlagDiagonal (toTC (Φ T))) (T : FiniteReference (I := I)) :
    ∑ j, controlledBranch Φ j T = discardedMap Φ T := by
  rw [← discardFlag_diagonalAssembly]
  simp only [controlledBranch_apply, diagonalAssembly_of_flagDiagonal _ (hc T), discardedMap_apply]

end CVQKD.VirtualSymmetry
