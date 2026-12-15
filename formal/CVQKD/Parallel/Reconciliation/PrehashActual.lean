import CVQKD.Parallel.Reconciliation.PrehashReference
import CVQKD.Parallel.Reconciliation.ReferenceChannel
import CVQKD.Parallel.Reconciliation.PrehashLeakage

/-! Actual dimension-eight soft announcements applied to a full continuous
XYE witness. The finite honest extension retains the entire original record
until later decoder/acceptance selection. The reference is the explicit
mixture of the literal finite Gaussian cell masses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap

variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- The actual independent uniform target and announced cell, with the full
original XY record retained as an honest extension. -/
def softDensity (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (w : Records n → HermitianTC E) (z : RawTargets n) (c : Announcement n q)
    (xy : Records n) : HermitianTC E :=
  if announce n hn q z xy.2 = c then ((2 : ℝ) ^ (2 * n))⁻¹ • w xy else 0

/-- The common target-independent finite Gaussian-Eve reference. -/
def softReference (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (s : L → ℝ) (σ : L → HermitianTC E) (μ : Measure L) :
    Announcement n q → HermitianTC E :=
  announcementEveReference n (canonicalAnnounce n hn q) s σ μ

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem softDensity_integrable (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {w : Records n → HermitianTC E} (hw : Integrable w (recordMeasure n))
    (z : RawTargets n) (c : Announcement n q) :
    Integrable (softDensity n hn q w z c) (recordMeasure n) := by
  have hc : MeasurableSet {xy : Records n | announce n hn q z xy.2 = c} :=
    (measurableSet_singleton c).preimage ((measurable_announce n hn q z).comp measurable_snd)
  convert! (hw.smul (((2 : ℝ) ^ (2 * n))⁻¹)).indicator hc using 1
  funext xy
  by_cases hxy : announce n hn q z xy.2 = c <;> simp [softDensity, hxy]

set_option linter.unusedSectionVars false in
theorem softDensity_positive (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {w : Records n → HermitianTC E} (hw : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (z : RawTargets n) (c : Announcement n q) :
    ∀ᵐ xy ∂recordMeasure n, Positive (softDensity n hn q w z c xy) := by
  filter_upwards [hw] with xy hxy
  unfold softDensity
  split_ifs
  · exact hxy.smul (by positivity)
  · exact positive_zero

/-- The reference is normalized across every finite announcement, with no
postselection normalization or reference-width lower bound. -/
theorem softReference_trace (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    (∑ c, realTrace (softReference n hn q s σ μ c)) = 1 :=
  announcementEve_trace n (measurable_canonicalAnnounce n hn q) hs hs0 hσ hσ0 hσ1

/-- The literal soft map transports the existing YE reference domination
from an explicit full XYE witness. The coefficient is exactly A / 2^(2*n). -/
theorem softDensity_domination (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1)
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (A : ℝ)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => w (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y))
    (z : RawTargets n) (c : Announcement n q) :
    operator (densityIntegral (softDensity n hn q w z c) (recordMeasure n)) ≤
      (A / (2 : ℝ) ^ (2 * n)) • operator (softReference n hn q s σ μ c) := by
  let k : Outcome n → ℝ := fun y => if announce n hn q z y = c then 1 else 0
  have hc : MeasurableSet {y : Outcome n | announce n hn q z y = c} :=
    (measurableSet_singleton c).preimage (measurable_announce n hn q z)
  have hk : Measurable k := Measurable.ite hc measurable_const measurable_const
  have hk0 : ∀ y, 0 ≤ k y := by intro y; dsimp [k]; split_ifs <;> norm_num
  have hk1 : ∀ y, k y ≤ 1 := by intro y; dsimp [k]; split_ifs <;> norm_num
  have hout := fullCell_domination k hk hk0 hk1 hwi hwp
    (gaussianEveReference_integrable n hs hs0 hσ hσ0 hσ1)
    (gaussianEveReference_positive n hs hs0 hσ hσ0 hσ1) A hdom
  have href : densityIntegral (selectedDensity k (gaussianEveReference n s σ μ)) volume =
      softReference n hn q s σ μ c := by
    have he : selectedDensity k (gaussianEveReference n s σ μ) =
        {y | announce n hn q z y = c}.indicator (gaussianEveReference n s σ μ) := by
      funext y
      by_cases hy : announce n hn q z y = c <;> simp [selectedDensity, k, hy]
    rw [he, gaussianEve_announcement_cell n (measurable_announce n hn q z) hs hs0 hσ hσ0 hσ1]
    apply densityIntegral_congr_ae
    exact Eventually.of_forall fun l => by
      simp only [gaussianCellMass_announce, referenceMass]
  rw [href] at hout
  have hi : Integrable (fun xy : Records n => k xy.2 • w xy) (recordMeasure n) :=
    selectedDensity_integrable (hk.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun xy => hk0 xy.2))
      (Eventually.of_forall (fun xy => hk1 xy.2)) hwi
  have hp : ∀ᵐ xy ∂recordMeasure n, Positive (k xy.2 • w xy) :=
    hwp.mono fun xy h => h.smul (hk0 xy.2)
  have he : softDensity n hn q w z c =
      (fun xy => ((2 : ℝ) ^ (2 * n))⁻¹ • (k xy.2 • w xy)) := by
    funext xy
    by_cases hxy : announce n hn q z xy.2 = c <;> simp [softDensity, k, hxy]
  rw [he, densityIntegral_smul hi hp (by positivity), map_smul]
  have h := smul_le_smul_of_nonneg_left hout (by positivity : 0 ≤ ((2 : ℝ) ^ (2 * n))⁻¹)
  simpa only [fullCell, recordMeasure, smul_smul, div_eq_mul_inv, mul_comm] using h

end CVQKD.Parallel.Reconciliation
