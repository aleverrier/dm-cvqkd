import CVQKD.Parallel.Reconciliation.PrehashTransport
import CVQKD.Parallel.Reconciliation.ReferenceCells

/-! The finite public reference is constructed from its actual Gaussian cell
masses and arbitrary separable Eve fibers. Full joint integrability, both
positive Fubini interchanges, and normalization are derived here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap

variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- Genuine Gaussian mixture with arbitrary Eve. -/
def gaussianEveReference (n : ℕ) (s : L → ℝ) (σ : L → HermitianTC E)
    (μ : Measure L) (y : Outcome n) : HermitianTC E :=
  densityIntegral (fun l => gaussianDensity n (s l) y • σ l) μ

/-- Constructed finite public reference, before all acceptance. -/
def announcementEveReference (n : ℕ) (announce : Outcome n → C)
    (s : L → ℝ) (σ : L → HermitianTC E) (μ : Measure L) (c : C) : HermitianTC E :=
  densityIntegral (fun l => gaussianCellMass n announce (s l) c • σ l) μ

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
/-- Joint trace-norm integrability uses the scalar Gaussian mass exactly one.
This does not restrict Eve to a finite-dimensional operator image. -/
theorem gaussianEveJoint_integrable (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    Integrable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2 • σ p.1)
      (μ.prod volume) := by
  apply (integrable_gaussianDensity_joint n hs hs0).mono'
    ((measurable_gaussianDensity_comp n hs).aestronglyMeasurable.smul hσ.comp_fst)
  filter_upwards [quasiMeasurePreserving_fst.ae hs0,
    quasiMeasurePreserving_fst.ae hσ0, quasiMeasurePreserving_fst.ae hσ1] with p hp h0 h1
  change ‖gaussianDensity n (s p.1) p.2 • σ p.1‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianDensity_nonneg n hp _),
    show ‖σ p.1‖ = realTrace (σ p.1) from h0.traceNorm_eq, h1, mul_one]

set_option linter.unusedSectionVars false in
theorem gaussianEveJoint_positive (n : ℕ) {s : L → ℝ}
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) :
    ∀ᵐ p : L × Outcome n ∂μ.prod volume,
      Positive (gaussianDensity n (s p.1) p.2 • σ p.1) := by
  filter_upwards [quasiMeasurePreserving_fst.ae hs0,
    quasiMeasurePreserving_fst.ae hσ0] with p hp h0
  exact h0.smul (gaussianDensity_nonneg n hp _)

/-- The genuine arbitrary-Eve Gaussian mixture is trace-norm integrable. -/
theorem gaussianEveReference_integrable (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    Integrable (gaussianEveReference n s σ μ) volume :=
  densityIntegral_fiber_integrable
    (gaussianEveJoint_integrable n hs hs0 hσ hσ0 hσ1).swap
    (measurePreserving_swap.quasiMeasurePreserving.ae
      (gaussianEveJoint_positive n hs0 hσ0))

theorem gaussianEveReference_positive (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    ∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (gaussianEveReference n s σ μ y) := by
  have hp := Measure.ae_ae_of_ae_prod
    (measurePreserving_swap.quasiMeasurePreserving.ae (gaussianEveJoint_positive n hs0 hσ0))
  filter_upwards [(gaussianEveJoint_integrable n hs hs0 hσ hσ0 hσ1).prod_left_ae, hp]
    with y hy hpy
  exact densityIntegral_positive hy hpy

set_option linter.unusedSectionVars false in
theorem announcementEve_integrable (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) (c : C) :
    Integrable (fun l => gaussianCellMass n announce (s l) c • σ l) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_gaussianCellMass_comp n ha hs c).aestronglyMeasurable.smul hσ)
  filter_upwards [hs0, hσ0, hσ1] with l hl h0 h1
  change ‖gaussianCellMass n announce (s l) c • σ l‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianCellMass_nonneg n announce hl c),
    show ‖σ l‖ = realTrace (σ l) from h0.traceNorm_eq, h1, mul_one]
  exact gaussianCellMass_le_one n ha hl c

theorem announcementEve_positive (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) (c : C) :
    Positive (announcementEveReference n announce s σ μ c) := by
  apply densityIntegral_positive (announcementEve_integrable n ha hs hs0 hσ hσ0 hσ1 c)
  filter_upwards [hs0, hσ0] with l hl h0
  exact h0.smul (gaussianCellMass_nonneg n announce hl c)

/-- Normalization is proved after the actual cell mixture has been formed. -/
theorem announcementEve_trace (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    (∑ c, realTrace (announcementEveReference n announce s σ μ c)) = 1 := by
  have hi (c : C) := announcementEve_integrable n ha hs hs0 hσ hσ0 hσ1 c
  have hp (c : C) : ∀ᵐ l ∂μ, Positive (gaussianCellMass n announce (s l) c • σ l) := by
    filter_upwards [hs0, hσ0] with l hl h0
    exact h0.smul (gaussianCellMass_nonneg n announce hl c)
  calc
    _ = ∑ c, ∫ l, realTrace (gaussianCellMass n announce (s l) c • σ l) ∂μ := by
      apply Finset.sum_congr rfl
      intro c _
      exact densityIntegral_trace (hi c) (hp c)
    _ = ∫ l, ∑ c, realTrace (gaussianCellMass n announce (s l) c • σ l) ∂μ :=
      (integral_finsetSum _ (fun c _ => traceCLM.integrable_comp (hi c))).symm
    _ = ∫ _l : L, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs0, hσ1] with l hl h1
      simp only [map_smul, h1, smul_eq_mul, mul_one]
      exact sum_gaussianCellMass n ha hl
    _ = 1 := by simp

set_option linter.unusedSectionVars false in
/-- Announcement-cell integration commutes with the Gaussian-Eve mixture.
Both sides are actual positive density integrals. -/
theorem gaussianEve_announcement_cell (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) (c : C) :
    densityIntegral ({y | announce y = c}.indicator (gaussianEveReference n s σ μ)) volume =
      announcementEveReference n announce s σ μ c := by
  let g : L × Outcome n → HermitianTC E :=
    fun p => if announce p.2 = c then gaussianDensity n (s p.1) p.2 • σ p.1 else 0
  have hc : MeasurableSet {p : L × Outcome n | announce p.2 = c} :=
    (measurableSet_singleton c).preimage (ha.comp measurable_snd)
  have hi : Integrable g (μ.prod volume) := by
    exact (gaussianEveJoint_integrable n hs hs0 hσ hσ0 hσ1).indicator hc
  have hp : ∀ᵐ p ∂μ.prod volume, Positive (g p) := by
    filter_upwards [gaussianEveJoint_positive n hs0 hσ0] with p h
    dsimp [g]
    split_ifs
    · exact h
    · exact positive_zero
  have hright : (fun y => densityIntegral (fun l => g (l,y)) μ) =
      {y | announce y = c}.indicator (gaussianEveReference n s σ μ) := by
    funext y
    by_cases hy : announce y = c
    · simp [g, hy, gaussianEveReference]
    · simp [g, hy]
  rw [← hright, densityIntegral_fubini_symm hi hp, ← densityIntegral_fubini hi hp]
  apply densityIntegral_congr_ae
  filter_upwards [hs0, hσ0] with l hl h0
  change densityIntegral (fun y => if announce y = c then
    gaussianDensity n (s l) y • σ l else 0) volume =
      gaussianCellMass n announce (s l) c • σ l
  have he : (fun y => if announce y = c then gaussianDensity n (s l) y • σ l else 0) =
      (fun y => gaussianCellDensity n announce (s l) c y • σ l) := by
    funext y
    simp only [gaussianCellDensity]
    split_ifs <;> simp
  rw [he]
  exact densityIntegral_smul_fixed (σ l) h0 (integrable_gaussianCellDensity n ha hl c)
    (Eventually.of_forall (gaussianCellDensity_nonneg n announce hl c))

end CVQKD.Parallel.Reconciliation
