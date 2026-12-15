import CVQKD.Parallel.ClippingAssembly.CFCFields

/-! Continuous clipping on the existing actual Gaussian component fields.
The only quantitative hypotheses in the component endpoint are the two
actual loss bounds. No canonical filter API or spectral loss expansion is
introduced here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator
  CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry ContinuousLinearMap

/-- The accepted full-record witness, using the literal CFC expressions. -/
def continuousClippingWitness (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix)
    (α β : ℝ) : Records n → HermitianTC (CanonicalCopy n) :=
  acceptedWitness n A Λ
    (cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) (operator (eveMarginal n Λ)))
    (fun y => cfc (fun x : ℝ => Real.sqrt (β / max β x)) (operator (bobConditional n Λ y)))

/-- The trace-normalized literal J=h(rho) rho h(rho). Normalization is
proved only at admissible parameters with 0<alpha<=1. -/
def continuousClippingReference (n : ℕ) (Λ : ParameterMatrix) (α : ℝ) :
    HermitianTC (CanonicalCopy n) :=
  reference (sandwichMap
    (cfc (fun x : ℝ => 1 / Real.sqrt (max α x)) (operator (eveMarginal n Λ)))
    (eveMarginal n Λ))

/-- Bob's literal filter is measurable for every fixed admissible component. -/
theorem actualClipping_G_measurable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {β : ℝ} (hβ : 0 < β) :
    AEStronglyMeasurable (fun y => cfc (fun x : ℝ => Real.sqrt (β / max β x))
      (operator (bobConditional n Λ y))) volume :=
  clipping_G_measurable aestronglyMeasurable_const
    (bobConditional_aestronglyMeasurable n hn Λ hΛ) (Eventually.of_forall fun _ => hβ)
    (Eventually.of_forall (bobConditional_positive n hn Λ hΛ))
    (Eventually.of_forall (bobConditional_trace n hn Λ hΛ))

/-- Strongest fixed-component assembly: actual fields, literal continuous
clipping, and only the marginal and Gaussian-weighted conditional losses
left as quantitative premises. Both honest records remain in the witness. -/
theorem actualContinuousClipping (n : ℕ) (hn : 0 < n)
    {A : Set (Records n)} (hA : MeasurableSet A)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {α β εE εc : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hE : filterLoss
      (cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) (operator (eveMarginal n Λ)))
      (eveMarginal n Λ) ≤ εE)
    (hc : (∫ y, gaussianDensity n (bobVariance Λ) y * filterLoss
      (cfc (fun x : ℝ => Real.sqrt (β / max β x)) (operator (bobConditional n Λ y)))
      (bobConditional n Λ y)) ≤ εc) :
    Integrable (continuousClippingWitness n A Λ α β) (recordMeasure n) ∧
    (∀ z, Positive (continuousClippingWitness n A Λ α β z)) ∧
    (∫ z, realTrace (continuousClippingWitness n A Λ α β z) ∂recordMeasure n) ≤ 1 ∧
    Positive (continuousClippingReference n Λ α) ∧
    realTrace (continuousClippingReference n Λ α) = 1 ∧
    Integrable (fun z => ‖componentDensity n A Λ z - continuousClippingWitness n A Λ α β z‖)
      (recordMeasure n) ∧
    (∫ z, ‖componentDensity n A Λ z - continuousClippingWitness n A Λ α β z‖ ∂recordMeasure n) ≤
      2 * Real.sqrt εc + 2 * Real.sqrt εE ∧
    (∀ y, operator (densityIntegral (fun x => continuousClippingWitness n A Λ α β (x,y)) volume) ≤
      ((β / α) * gaussianDensity n (bobVariance Λ) y) •
        operator (continuousClippingReference n Λ α)) := by
  have hp := eveMarginal_positive n hn Λ hΛ
  have ht := eveMarginal_trace n hn Λ hΛ
  have hF := clipping_F_contraction α (operator (eveMarginal n Λ))
  have hG := fun y => clipping_G_contraction hβ (operator (bobConditional n Λ y))
  have hJ := clipping_J_bounds hα hα1 hp ht
  exact actualComponentAssembly n hn hA Λ hΛ _ _ _ hF.1 hF.2
    (actualClipping_G_measurable n hn Λ hΛ hβ) (fun y => (hG y).1) (fun y => (hG y).2)
    hJ.1 (clipping_J_operator hα hp) hβ.le hJ.2.2.2.1 hJ.2.2.2.2
    (fun y => (clipping_G_caps hβ (bobConditional_positive n hn Λ hΛ y)).1)
    (fun y => (clipping_G_caps hβ (bobConditional_positive n hn Λ hΛ y)).2) hE hc

/-- Joint variable-alpha operator-norm regularity on the actual marginal. -/
theorem actualClipping_F_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {α : ParameterMatrix → ℝ}
    (ha : AEStronglyMeasurable α (normalizedMeasure n η))
    (ha0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < α Λ) :
    AEStronglyMeasurable (fun Λ => cfc (fun x : ℝ => Real.sqrt (min 1 (x / α Λ)))
      (operator (eveMarginal n Λ))) (normalizedMeasure n η) :=
  clipping_F_measurable ha (eveMarginal_aestronglyMeasurable n hn hη0 hη1) ha0
    ((ae_parameter_posDef n hη1).mono fun Λ hΛ => eveMarginal_positive n (by omega) Λ hΛ)
    ((ae_parameter_posDef n hη1).mono fun Λ hΛ => eveMarginal_trace n (by omega) Λ hΛ)

/-- Joint variable-beta regularity keeps the Bob record in the conditional
state. No integrability of the unweighted normalized conditional is assumed. -/
theorem actualClipping_G_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {β : ParameterMatrix → ℝ}
    (hb : AEStronglyMeasurable β (normalizedMeasure n η))
    (hb0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < β Λ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n =>
      cfc (fun x : ℝ => Real.sqrt (β p.1 / max (β p.1) x)) (operator (bobConditional n p.1 p.2)))
      ((normalizedMeasure n η).prod volume) := by
  have hΛ : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      (1 - p.1 * p.1.conjTranspose).PosDef :=
    quasiMeasurePreserving_fst.ae (ae_parameter_posDef n hη1)
  exact clipping_G_measurable hb.comp_fst
    (bobConditional_aestronglyMeasurable_joint n hn hη0 hη1)
    (quasiMeasurePreserving_fst.ae hb0)
    (hΛ.mono fun p hp => bobConditional_positive n (by omega) p.1 hp p.2)
    (hΛ.mono fun p hp => bobConditional_trace n (by omega) p.1 hp p.2)

/-- Joint measurability of literal J in trace norm. Alpha can approach zero. -/
theorem actualClipping_J_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {α : ParameterMatrix → ℝ}
    (ha : AEStronglyMeasurable α (normalizedMeasure n η))
    (ha0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < α Λ) :
    AEStronglyMeasurable (fun Λ => sandwichMap
      (cfc (fun x : ℝ => 1 / Real.sqrt (max (α Λ) x)) (operator (eveMarginal n Λ)))
      (eveMarginal n Λ)) (normalizedMeasure n η) :=
  clipping_J_measurable ha (eveMarginal_aestronglyMeasurable n hn hη0 hη1) ha0
    ((ae_parameter_posDef n hη1).mono fun Λ hΛ => eveMarginal_positive n (by omega) Λ hΛ)
    ((ae_parameter_posDef n hη1).mono fun Λ hΛ => eveMarginal_trace n (by omega) Λ hΛ)

theorem continuousClippingReference_measurable (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {α : ParameterMatrix → ℝ}
    (ha : AEStronglyMeasurable α (normalizedMeasure n η))
    (ha0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < α Λ) :
    AEStronglyMeasurable (fun Λ => continuousClippingReference n Λ (α Λ)) (normalizedMeasure n η) :=
  reference_measurable (actualClipping_J_measurable_joint n hn hη0 hη1 ha ha0)

set_option maxHeartbeats 800000 in
/-- Joint trace-norm integrability of the actual full-record clipped
witness follows from contraction, independently of the loss inequalities. -/
theorem continuousClippingWitness_integrable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A)
    {α β : ParameterMatrix → ℝ}
    (ha : AEStronglyMeasurable α (normalizedMeasure n η))
    (hb : AEStronglyMeasurable β (normalizedMeasure n η))
    (ha0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < α Λ)
    (hb0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < β Λ) :
    Integrable (fun p : ParameterMatrix × Records n =>
      continuousClippingWitness n A p.1 (α p.1) (β p.1) p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  let F : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n := fun Λ =>
    cfc (fun x : ℝ => Real.sqrt (min 1 (x / α Λ))) (operator (eveMarginal n Λ))
  let G : ParameterMatrix → Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n := fun Λ y =>
    cfc (fun x : ℝ => Real.sqrt (β Λ / max (β Λ) x)) (operator (bobConditional n Λ y))
  have hFm : AEStronglyMeasurable F (normalizedMeasure n η) :=
    actualClipping_F_measurable_joint n hn hη0 hη1 ha ha0
  have hGm : AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => G p.1 p.2)
      ((normalizedMeasure n η).prod volume) :=
    actualClipping_G_measurable_joint n hn hη0 hη1 hb hb0
  have hFn : ∀ᵐ Λ ∂normalizedMeasure n η, ‖F Λ‖ ≤ 1 := by
    apply Eventually.of_forall
    intro Λ
    exact positiveContraction_norm_le (F Λ)
      (clipping_F_contraction (α Λ) (operator (eveMarginal n Λ))).1
      (clipping_F_contraction (α Λ) (operator (eveMarginal n Λ))).2
  have hGn : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      ‖G p.1 p.2‖ ≤ 1 := by
    filter_upwards [quasiMeasurePreserving_fst.ae hb0] with p hp
    exact positiveContraction_norm_le (G p.1 p.2)
      (clipping_G_contraction hp (operator (bobConditional n p.1 p.2))).1
      (clipping_G_contraction hp (operator (bobConditional n p.1 p.2))).2
  change Integrable (fun p : ParameterMatrix × Records n =>
    acceptedWitness n A p.1 (F p.1) (G p.1) p.2) _
  exact acceptedWitness_integrable_joint n hn hη0 hη1 hA hFm hGm hFn hGn

end CVQKD.Parallel.ClippingAssembly
