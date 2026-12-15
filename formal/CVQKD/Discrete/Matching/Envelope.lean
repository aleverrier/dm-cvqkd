import CVQKD.Discrete.Matching.Cells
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

def cellWeight (hn : 4 ∣ n) (z : RawTargets n) (c : Announcement n q) (y : Outcome n) : ℝ :=
  if announce n hn q z y = c then 1 else 0

theorem cell_measurable (hn : 4 ∣ n) (z : RawTargets n) (c : Announcement n q) :
    Measurable (cellWeight hn z c) :=
  Measurable.ite ((measurableSet_singleton c).preimage (measurable_announce _ _ _ _))
    measurable_const measurable_const

def cellOutput (hn : 4 ∣ n) (f : Sample n m → HermitianTC E)
    (z : RawTargets n) (c : Announcement n q) :=
  densityIntegral (fun x => cellWeight hn z c x.1 • f x) (sampleMeasure n m)

/-- The reference is independent of Bob's private raw target. No decoder,
syndrome, verification or final hash appears in this condition. -/
def CellBound (hn : 4 ∣ n) (q : Quantization) (f : Sample n m → HermitianTC E) (A : ℝ) :=
  ∃ S : Announcement n q → HermitianTC E, (∀ c, Positive (S c)) ∧
    (∑ c, realTrace (S c)) ≤ 1 ∧ ∀ z c, operator (cellOutput hn f z c) ≤ A • operator (S c)

variable {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]

/-- The actual eight-dimensional finite announcements have a common
reference for every mixture of centered isotropic conditional densities. -/
theorem gaussian_cells (hn : 4 ∣ n) (q : Quantization)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ i ∂μ, 0 < s i)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ i ∂μ, Positive (σ i)) (hσ1 : ∀ᵐ i ∂μ, realTrace (σ i) = 1)
    {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x)) (A : ℝ)
    (hd : ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤
      A • operator (gaussianEveReference n s σ μ y)) :
    CellBound hn q f A := by
  refine ⟨softReference n hn q s σ μ, announcementEve_positive n
    (measurable_canonicalAnnounce n hn q) hs hs0 hσ hσ0 hσ1,
    (softReference_trace n hn q hs hs0 hσ hσ0 hσ1).le,?_⟩
  intro z c
  have hh := word_cell (cellWeight hn z c) (cell_measurable hn z c)
    (fun y => by unfold cellWeight; split <;> norm_num)
    (fun y => by unfold cellWeight; split <;> norm_num) hf hp
    (gaussianEveReference_integrable n hs hs0 hσ hσ0 hσ1)
    (gaussianEveReference_positive n hs hs0 hσ hσ0 hσ1) A hd
  have href : densityIntegral (selectedDensity (cellWeight hn z c)
      (gaussianEveReference n s σ μ)) volume = softReference n hn q s σ μ c := by
    have he : selectedDensity (cellWeight hn z c) (gaussianEveReference n s σ μ) =
        {y | announce n hn q z y = c}.indicator (gaussianEveReference n s σ μ) := by
      funext y
      by_cases hy : announce n hn q z y = c <;> simp [selectedDensity,cellWeight,hy]
    rw [he, gaussianEve_announcement_cell n (measurable_announce n hn q z)
      hs hs0 hσ hσ0 hσ1]
    apply densityIntegral_congr_ae
    exact Eventually.of_forall fun i => by simp only [gaussianCellMass_announce,referenceMass]
  rw [href] at hh
  exact hh

end CVQKD.Discrete
