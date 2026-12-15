import CVQKD.Parallel.ClippingAssembly.Assembly

/-! Acceptance is applied only after the unrestricted estimates. The full
classical record space and subnormalization are preserved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator
  CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry ContinuousLinearMap

/-- Original measurable acceptance event applied to the full witness. -/
def acceptedWitness (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) :
    Records n → HermitianTC (CanonicalCopy n) := A.indicator (fullWitness n Λ F G)

section Indicator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [MeasurableSpace X] [CompleteSpace H] in
theorem indicator_positive {f : X → HermitianTC H} (hf : ∀ x, Positive (f x))
    (A : Set X) (x : X) : Positive (A.indicator f x) := by
  classical
  by_cases hx : x ∈ A
  · simpa only [Set.indicator_of_mem hx] using hf x
  · simp only [Set.indicator_of_notMem hx]
    exact positive_zero

omit [MeasurableSpace X] [CompleteSpace H] in
theorem indicator_operator_le {f : X → HermitianTC H} (hf : ∀ x, Positive (f x))
    (A : Set X) (x : X) : operator (A.indicator f x) ≤ operator (f x) := by
  classical
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, le_refl]
  · simpa only [Set.indicator_of_notMem hx, map_zero] using
      (nonneg_iff_isPositive _).mpr (hf x)

omit [MeasurableSpace X] in
theorem indicator_error_le (A : Set X) (f g : X → HermitianTC H) (x : X) :
    ‖A.indicator f x - A.indicator g x‖ ≤ ‖f x - g x‖ := by
  classical
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, le_refl]
  · simp only [Set.indicator_of_notMem hx, sub_self, norm_zero, norm_nonneg]

/-- Neither accepted argument is divided by its passing probability. -/
theorem indicator_error_integral_le {A : Set X} (hA : MeasurableSet A)
    {f g : X → HermitianTC H} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, ‖A.indicator f x - A.indicator g x‖ ∂μ) ≤ ∫ x, ‖f x - g x‖ ∂μ :=
  integral_mono_ae ((hf.indicator hA).sub (hg.indicator hA)).norm (hf.sub hg).norm
    (Eventually.of_forall (indicator_error_le A f g))

end Indicator

/-- The original accepted component is the indicator of the unaccepted one. -/
theorem componentDensity_indicator (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix) :
    componentDensity n A Λ = A.indicator (componentDensity n Set.univ Λ) := by
  simp only [componentDensity, acceptedDensity, Set.indicator_univ]

theorem acceptedWitness_fiber_integrable (n : ℕ) (hn : 0 < n)
    {A : Set (Records n)} (hA : MeasurableSet A)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    Integrable (fun x => acceptedWitness n A Λ F G (x,y)) volume := by
  exact (fullWitness_fiber_integrable n hn Λ hΛ F G y).indicator
    (hA.preimage (measurable_id.prodMk measurable_const))

/-- All fixed-component conclusions for the explicit accepted full witness
and trace-normalized reference, from explicit bounded-filter/loss premises. -/
theorem actualComponentAssembly (n : ℕ) (hn : 0 < n)
    {A : Set (Records n)} (hA : MeasurableSet A)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (J : HermitianTC (CanonicalCopy n)) {α β εE εc : ℝ}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG : AEStronglyMeasurable G volume)
    (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hJ : Positive J) (hJop : operator J = F ^ 2)
    (hβ : 0 ≤ β) (hD1 : 1 ≤ realTrace J) (hDa : realTrace J ≤ 1 / α)
    (hGc : ∀ y, operator (sandwichMap (G y) (bobConditional n Λ y)) ≤
      operator (bobConditional n Λ y))
    (hGb : ∀ y, operator (sandwichMap (G y) (bobConditional n Λ y)) ≤
      β • (1 : CanonicalCopy n →L[ℂ] CanonicalCopy n))
    (hE : filterLoss F (eveMarginal n Λ) ≤ εE)
    (hc : (∫ y, gaussianDensity n (bobVariance Λ) y *
      filterLoss (G y) (bobConditional n Λ y)) ≤ εc) :
    Integrable (acceptedWitness n A Λ F G) (recordMeasure n) ∧
    (∀ z, Positive (acceptedWitness n A Λ F G z)) ∧
    (∫ z, realTrace (acceptedWitness n A Λ F G z) ∂recordMeasure n) ≤ 1 ∧
    Positive (reference J) ∧ realTrace (reference J) = 1 ∧
    Integrable (fun z => ‖componentDensity n A Λ z - acceptedWitness n A Λ F G z‖)
      (recordMeasure n) ∧
    (∫ z, ‖componentDensity n A Λ z - acceptedWitness n A Λ F G z‖ ∂recordMeasure n) ≤
      2 * Real.sqrt εc + 2 * Real.sqrt εE ∧
    (∀ y, operator (densityIntegral (fun x => acceptedWitness n A Λ F G (x,y)) volume) ≤
      ((β / α) * gaussianDensity n (bobVariance Λ) y) • operator (reference J)) := by
  have hFn := positiveContraction_norm_le F hF0 hF1
  have hGn : ∀ y, ‖G y‖ ≤ 1 := fun y => positiveContraction_norm_le (G y) (hG0 y) (hG1 y)
  have hfull := fullWitness_integrable n Λ F hG hGn
  have haccept : Integrable (acceptedWitness n A Λ F G) (recordMeasure n) := hfull.indicator hA
  have hpos : ∀ z, Positive (acceptedWitness n A Λ F G z) :=
    indicator_positive (fullWitness_positive n Λ F G) A
  refine ⟨haccept, hpos, ?_, reference_positive hJ, reference_trace hD1,
    ((componentDensity_integrable_records n hA Λ).sub haccept).norm, ?_, ?_⟩
  · apply le_trans _ (fullWitness_mass n hn Λ hΛ F hFn hG hGn)
    exact integral_mono_ae (traceCLM.integrable_comp haccept) (traceCLM.integrable_comp hfull)
      (Eventually.of_forall fun z => trace_mono (indicator_operator_le
        (fullWitness_positive n Λ F G) A z))
  · rw [componentDensity_indicator]
    exact (indicator_error_integral_le hA
      (componentDensity_integrable_records n MeasurableSet.univ Λ) hfull).trans
        (fullWitness_error n hn Λ hΛ F hF0 hF1 hG hG0 hG1 hGc hE hc).2
  · intro y
    apply le_trans _ (fullWitness_domination n hn Λ hΛ F hF0 hJ hJop hβ hD1 hDa hGb y)
    exact densityIntegral_operator_mono (acceptedWitness_fiber_integrable n hn hA Λ hΛ F G y)
      (fullWitness_fiber_integrable n hn Λ hΛ F G y)
      (Eventually.of_forall fun x => hpos (x,y))
      (Eventually.of_forall fun x => fullWitness_positive n Λ F G (x,y))
      (Eventually.of_forall fun x => indicator_operator_le (fullWitness_positive n Λ F G) A (x,y))

/-- Exact advertised clipping constant after the two quantitative losses
are each bounded by exp(-t). -/
theorem two_sqrt_exp_error (t : ℝ) :
    2 * Real.sqrt (Real.exp (-t)) + 2 * Real.sqrt (Real.exp (-t)) =
      4 * Real.exp (-t / 2) := by
  rw [← Real.exp_half]
  ring

end CVQKD.Parallel.ClippingAssembly
