import CVQKD.Parallel.ClippingAssembly.Defaults

/-! The defaulted actual family, with quantitative losses kept explicit.
This is an assembly result and deliberately does not construct the project's
ComponentCertificates: spectral losses and confidence selection remain to
be integrated by their owners. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Classical
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator
  CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Resolution ContinuousLinearMap

set_option maxHeartbeats 800000 in
/-- Complete actual-family assembly, with explicit measurable defaults.
Only the two displayed actual loss inequalities are quantitative premises;
threshold admissibility and the original parameter/acceptance domains are
listed separately. -/
theorem actualContinuousClipping_family (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A)
    {α β : ParameterMatrix → ℝ} (ha : Measurable α) (hb : Measurable β)
    (ha0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < α Λ)
    (ha1 : ∀ᵐ Λ ∂normalizedMeasure n η, α Λ ≤ 1)
    (hb0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < β Λ)
    {εE εc : ℝ}
    (hE : ∀ᵐ Λ ∂normalizedMeasure n η, filterLoss
      (cfc (fun x : ℝ => Real.sqrt (min 1 (x / α Λ))) (operator (eveMarginal n Λ)))
      (eveMarginal n Λ) ≤ εE)
    (hc : ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ y, gaussianDensity n (bobVariance Λ) y * filterLoss
        (cfc (fun x : ℝ => Real.sqrt (β Λ / max (β Λ) x)) (operator (bobConditional n Λ y)))
        (bobConditional n Λ y)) ≤ εc) :
    Integrable (fun p : ParameterMatrix × Records n =>
      totalClippingWitness n A p.1 (α p.1) (β p.1) p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) ∧
    (∀ Λ z, Positive (totalClippingWitness n A Λ (α Λ) (β Λ) z)) ∧
    (∀ Λ, Integrable (totalClippingWitness n A Λ (α Λ) (β Λ)) (recordMeasure n)) ∧
    (∀ Λ, (∫ z, realTrace (totalClippingWitness n A Λ (α Λ) (β Λ) z) ∂recordMeasure n) ≤ 1) ∧
    AEStronglyMeasurable (fun Λ => totalClippingReference n Λ (α Λ) (β Λ)) (normalizedMeasure n η) ∧
    (∀ Λ, Positive (totalClippingReference n Λ (α Λ) (β Λ)) ∧
      realTrace (totalClippingReference n Λ (α Λ) (β Λ)) = 1) ∧
    (∀ Λ, Integrable (fun z => ‖componentDensity n A Λ z -
      totalClippingWitness n A Λ (α Λ) (β Λ) z‖) (recordMeasure n)) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, ‖componentDensity n A Λ z - totalClippingWitness n A Λ (α Λ) (β Λ) z‖ ∂recordMeasure n) ≤
        2 * Real.sqrt εc + 2 * Real.sqrt εE ∧
      (∀ y, operator (densityIntegral
        (fun x => totalClippingWitness n A Λ (α Λ) (β Λ) (x,y)) volume) ≤
        ((β Λ / α Λ) * gaussianDensity n (bobVariance Λ) y) •
          operator (totalClippingReference n Λ (α Λ) (β Λ)))) := by
  have hn0 : 0 < n := by omega
  refine ⟨totalClippingWitness_integrable_joint n hn hη0 hη1 hA ha hb,
    (fun Λ z => totalClippingWitness_positive n A Λ (α Λ) (β Λ) z),
    (fun Λ => totalClippingWitness_integrable n hn0 hA Λ (α Λ) (β Λ)),
    (fun Λ => totalClippingWitness_mass n hn0 hA Λ (α Λ) (β Λ)),
    totalClippingReference_measurable n hn hη0 hη1 ha hb,
    (fun Λ => totalClippingReference_normalized n hn0 Λ (α Λ) (β Λ)), ?_, ?_⟩
  · intro Λ
    exact ((componentDensity_integrable_records n hA Λ).sub
      (totalClippingWitness_integrable n hn0 hA Λ (α Λ) (β Λ))).norm
  · filter_upwards [ae_parameter_posDef n hη1, ha0, ha1, hb0, hE, hc]
      with Λ hΛ haΛ ha1Λ hbΛ hEΛ hcΛ
    have hv : clippingAdmissible Λ (α Λ) (β Λ) := ⟨hΛ,haΛ,ha1Λ,hbΛ⟩
    rcases actualContinuousClipping n hn0 hA Λ hΛ haΛ ha1Λ hbΛ hEΛ hcΛ with
      ⟨_, _, _, _, _, _, he, hd⟩
    simpa only [totalClippingWitness, totalClippingReference, if_pos hv] using And.intro he hd

/-- Exact advertised exponential error, on the actual accepted full-record
witness with defaults, when each actual loss is at most exp(-t). -/
theorem actualContinuousClipping_exp_error (n : ℕ) (hn : 0 < n)
    {A : Set (Records n)} (hA : MeasurableSet A) (Λ : ParameterMatrix)
    {α β : ℝ} (hv : clippingAdmissible Λ α β) (t : ℝ)
    (hE : filterLoss
      (cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) (operator (eveMarginal n Λ)))
      (eveMarginal n Λ) ≤ Real.exp (-t))
    (hc : (∫ y, gaussianDensity n (bobVariance Λ) y * filterLoss
      (cfc (fun x : ℝ => Real.sqrt (β / max β x)) (operator (bobConditional n Λ y)))
      (bobConditional n Λ y)) ≤ Real.exp (-t)) :
    (∫ z, ‖componentDensity n A Λ z - totalClippingWitness n A Λ α β z‖ ∂recordMeasure n) ≤
      4 * Real.exp (-t / 2) := by
  rcases actualContinuousClipping n hn hA Λ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hE hc with
    ⟨_, _, _, _, _, _, he, _⟩
  simpa only [totalClippingWitness, if_pos hv, two_sqrt_exp_error] using he

end CVQKD.Parallel.ClippingAssembly
