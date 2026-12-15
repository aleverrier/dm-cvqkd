import CVQKD.Parallel.ClippingAssembly.ActualClipping

/-! Explicit measurable defaults: zero full witness and a fixed normalized
vacuum reference outside the admissible component/threshold domain. The
default construction is regular for arbitrary measurable threshold fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Classical
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator
  CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Resolution ContinuousLinearMap

/-- Exact validity domain for the literal clipping formulas. -/
def clippingAdmissible (Λ : ParameterMatrix) (α β : ℝ) : Prop :=
  Λ ∈ matrixBall ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β

/-- A normalized occupation vacuum in the full, infinite-dimensional copy. -/
def defaultReference (n : ℕ) : HermitianTC (CanonicalCopy n) :=
  rankOneHermitian (occupationKet (0 : Occupation (ABModes n)))

theorem defaultReference_positive (n : ℕ) : Positive (defaultReference n) :=
  rankOneHermitian_positive _

theorem defaultReference_trace (n : ℕ) : realTrace (defaultReference n) = 1 := by
  simp only [defaultReference, rankOneHermitian_trace, occupationKet_norm_sq]

/-- Invalid parameters or thresholds get zero full-record witness. -/
def totalClippingWitness (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix)
    (α β : ℝ) (z : Records n) : HermitianTC (CanonicalCopy n) :=
  if clippingAdmissible Λ α β then continuousClippingWitness n A Λ α β z else 0

/-- Invalid parameters or thresholds get the fixed normalized vacuum. -/
def totalClippingReference (n : ℕ) (Λ : ParameterMatrix) (α β : ℝ) :
    HermitianTC (CanonicalCopy n) :=
  if clippingAdmissible Λ α β then continuousClippingReference n Λ α else defaultReference n

theorem clippingAdmissible_measurable {α β : ParameterMatrix → ℝ}
    (ha : Measurable α) (hb : Measurable β) :
    MeasurableSet {Λ | clippingAdmissible Λ (α Λ) (β Λ)} :=
  measurableSet_matrixBall.inter ((measurableSet_lt measurable_const ha).inter
    ((measurableSet_le ha measurable_const).inter (measurableSet_lt measurable_const hb)))

/-- Positive scalar extension used only to establish regularity of the
defaulted witness. It is exactly the input at positive thresholds. -/
def positiveThreshold (a : ℝ) : ℝ := if 0 < a then a else 1

theorem positiveThreshold_pos (a : ℝ) : 0 < positiveThreshold a := by
  by_cases ha : 0 < a <;> simp [positiveThreshold, ha]

theorem positiveThreshold_of_pos {a : ℝ} (ha : 0 < a) : positiveThreshold a = a := by
  simp only [positiveThreshold, if_pos ha]

theorem positiveThreshold_measurable : Measurable positiveThreshold :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const

/-- Joint integrability even when input threshold fields are invalid on a
set of positive measure. The explicit default is zero on that set. -/
theorem totalClippingWitness_integrable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A)
    {α β : ParameterMatrix → ℝ} (ha : Measurable α) (hb : Measurable β) :
    Integrable (fun p : ParameterMatrix × Records n =>
      totalClippingWitness n A p.1 (α p.1) (β p.1) p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  have hm := continuousClippingWitness_integrable_joint n hn hη0 hη1 hA
    (positiveThreshold_measurable.comp ha).aestronglyMeasurable
    (positiveThreshold_measurable.comp hb).aestronglyMeasurable
    (Eventually.of_forall fun Λ => positiveThreshold_pos (α Λ))
    (Eventually.of_forall fun Λ => positiveThreshold_pos (β Λ))
  apply (hm.indicator ((clippingAdmissible_measurable ha hb).preimage measurable_fst)).congr
  apply Eventually.of_forall
  intro p
  by_cases hv : clippingAdmissible p.1 (α p.1) (β p.1)
  · simp [Set.indicator, totalClippingWitness, hv,
      positiveThreshold_of_pos hv.2.1, positiveThreshold_of_pos hv.2.2.2]
  · simp [Set.indicator, totalClippingWitness, hv]

/-- Trace-norm reference measurability needs no threshold integrability
or uniform positive lower bound. -/
theorem totalClippingReference_measurable (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {α β : ParameterMatrix → ℝ}
    (ha : Measurable α) (hb : Measurable β) :
    AEStronglyMeasurable (fun Λ => totalClippingReference n Λ (α Λ) (β Λ))
      (normalizedMeasure n η) := by
  have hm := continuousClippingReference_measurable n hn hη0 hη1
    (positiveThreshold_measurable.comp ha).aestronglyMeasurable
    (Eventually.of_forall fun Λ => positiveThreshold_pos (α Λ))
  have hs := clippingAdmissible_measurable ha hb
  have hc : AEStronglyMeasurable (fun _ : ParameterMatrix => defaultReference n)
      (normalizedMeasure n η) := aestronglyMeasurable_const
  apply ((hm.indicator hs).add (hc.indicator hs.compl)).congr
  apply Eventually.of_forall
  intro Λ
  by_cases hv : clippingAdmissible Λ (α Λ) (β Λ)
  · simp [Set.indicator, hv, totalClippingReference, positiveThreshold_of_pos hv.2.1]
  · simp [Set.indicator, hv, totalClippingReference]

/-- The defaulted reference is positive and normalized at every parameter,
including those outside the matrix ball. -/
theorem totalClippingReference_normalized (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (α β : ℝ) :
    Positive (totalClippingReference n Λ α β) ∧ realTrace (totalClippingReference n Λ α β) = 1 := by
  by_cases hv : clippingAdmissible Λ α β
  · have hJ := clipping_J_bounds hv.2.1 hv.2.2.1
      (eveMarginal_positive n hn Λ hv.1) (eveMarginal_trace n hn Λ hv.1)
    simpa only [totalClippingReference, if_pos hv, continuousClippingReference] using
      And.intro (reference_positive hJ.1) (reference_trace hJ.2.2.2.1)
  · simpa only [totalClippingReference, if_neg hv] using
      And.intro (defaultReference_positive n) (defaultReference_trace n)

theorem totalClippingWitness_positive (n : ℕ) (A : Set (Records n))
    (Λ : ParameterMatrix) (α β : ℝ) (z : Records n) :
    Positive (totalClippingWitness n A Λ α β z) := by
  by_cases hv : clippingAdmissible Λ α β
  · simpa only [totalClippingWitness, if_pos hv, continuousClippingWitness, acceptedWitness] using
      indicator_positive (fullWitness_positive n Λ _ _) A z
  · simpa only [totalClippingWitness, if_neg hv] using
      (positive_zero : Positive (0 : HermitianTC (CanonicalCopy n)))

/-- Pointwise component integrability also holds on the default branch. -/
theorem totalClippingWitness_integrable (n : ℕ) (hn : 0 < n)
    {A : Set (Records n)} (hA : MeasurableSet A) (Λ : ParameterMatrix) (α β : ℝ) :
    Integrable (totalClippingWitness n A Λ α β) (recordMeasure n) := by
  change Integrable (fun z : Records n => totalClippingWitness n A Λ α β z) _
  by_cases hv : clippingAdmissible Λ α β
  · have hg := actualClipping_G_measurable n hn Λ hv.1 hv.2.2.2
    have hi := fullWitness_integrable n Λ
      (cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) (operator (eveMarginal n Λ))) hg
      (fun y => positiveContraction_norm_le _ (clipping_G_contraction hv.2.2.2 _).1
        (clipping_G_contraction hv.2.2.2 _).2)
    simpa only [totalClippingWitness, if_pos hv, continuousClippingWitness, acceptedWitness] using
      hi.indicator hA
  · simp only [totalClippingWitness, if_neg hv]
    exact integrable_zero _ _ _

/-- Every defaulted component has mass at most one, independently of the
quantitative loss bounds. -/
theorem totalClippingWitness_mass (n : ℕ) (hn : 0 < n)
    {A : Set (Records n)} (hA : MeasurableSet A) (Λ : ParameterMatrix) (α β : ℝ) :
    (∫ z, realTrace (totalClippingWitness n A Λ α β z) ∂recordMeasure n) ≤ 1 := by
  by_cases hv : clippingAdmissible Λ α β
  · have h := actualContinuousClipping n hn hA Λ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
      (le_refl (filterLoss _ _)) (le_refl (∫ y, gaussianDensity n (bobVariance Λ) y *
        filterLoss (cfc (fun x : ℝ => Real.sqrt (β / max β x))
          (operator (bobConditional n Λ y))) (bobConditional n Λ y)))
    simpa only [totalClippingWitness, if_pos hv] using h.2.2.1
  · simp only [totalClippingWitness, if_neg hv, map_zero, integral_zero]
    norm_num

end CVQKD.Parallel.ClippingAssembly
