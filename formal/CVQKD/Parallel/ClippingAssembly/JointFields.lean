import CVQKD.Parallel.ClippingAssembly.Acceptance

/-! Joint trace-norm regularity for the full retained witness and its
reference. Only the original parameter and record measures are used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator
  CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry ContinuousLinearMap

section Lift
variable {P X Y V : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure X} {κ : Measure Y} [SFinite μ] [SFinite ν] [SFinite κ]
  [TopologicalSpace V]

/-- Drop Alice only in the controlling filter field, while retaining Alice
in the witness domain. The product reordering is measure preserving. -/
theorem bobField_lift_measurable {f : P × Y → V}
    (hf : AEStronglyMeasurable f (μ.prod κ)) :
    AEStronglyMeasurable (fun p : P × (X × Y) => f (p.1,p.2.2)) (μ.prod (ν.prod κ)) := by
  have h := (measurePreserving_prodAssoc μ κ ν).symm.comp
    ((MeasurePreserving.id μ).prod (measurePreserving_swap (μ := ν) (ν := κ)))
  exact hf.comp_fst.comp_quasiMeasurePreserving h.quasiMeasurePreserving

theorem bobProperty_lift_ae {Q : P × Y → Prop}
    (hQ : ∀ᵐ p ∂μ.prod κ, Q p) :
    ∀ᵐ p : P × (X × Y) ∂μ.prod (ν.prod κ), Q (p.1,p.2.2) := by
  have h := (measurePreserving_prodAssoc μ κ ν).symm.comp
    ((MeasurePreserving.id μ).prod (measurePreserving_swap (μ := ν) (ν := κ)))
  exact h.quasiMeasurePreserving.ae (quasiMeasurePreserving_fst.ae hQ)

end Lift

/-- Explicit filter measurability yields joint trace-norm measurability of
the actual full witness by the genuine sandwich continuity theorem. -/
theorem fullWitness_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    {F : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    {G : ParameterMatrix → Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hF : AEStronglyMeasurable F (normalizedMeasure n η))
    (hG : AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => G p.1 p.2)
      ((normalizedMeasure n η).prod volume)) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Records n =>
      fullWitness n p.1 (F p.1) (G p.1) p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact sandwichField_measurable hF.comp_fst (sandwichField_measurable
    (bobField_lift_measurable hG)
    (componentDensity_aestronglyMeasurable_joint n hn hη0 hη1 MeasurableSet.univ))

/-- Joint witness integrability is a consequence of contraction and the
already integrable original density. There is no uniform threshold bound. -/
theorem fullWitness_integrable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    {F : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    {G : ParameterMatrix → Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hF : AEStronglyMeasurable F (normalizedMeasure n η))
    (hG : AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => G p.1 p.2)
      ((normalizedMeasure n η).prod volume))
    (hFn : ∀ᵐ Λ ∂normalizedMeasure n η, ‖F Λ‖ ≤ 1)
    (hGn : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      ‖G p.1 p.2‖ ≤ 1) :
    Integrable (fun p : ParameterMatrix × Records n => fullWitness n p.1 (F p.1) (G p.1) p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  exact sandwichField_integrable hF.comp_fst
    (sandwichField_integrable (bobField_lift_measurable hG)
      (componentDensity_integrable_joint n hn hη0 hη1 MeasurableSet.univ)
      (bobProperty_lift_ae hGn))
    (quasiMeasurePreserving_fst.ae hFn)

/-- Acceptance preserves joint integrability on the unchanged full records. -/
theorem acceptedWitness_integrable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A)
    {F : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    {G : ParameterMatrix → Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hF : AEStronglyMeasurable F (normalizedMeasure n η))
    (hG : AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => G p.1 p.2)
      ((normalizedMeasure n η).prod volume))
    (hFn : ∀ᵐ Λ ∂normalizedMeasure n η, ‖F Λ‖ ≤ 1)
    (hGn : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      ‖G p.1 p.2‖ ≤ 1) :
    Integrable (fun p : ParameterMatrix × Records n => acceptedWitness n A p.1 (F p.1) (G p.1) p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  exact (fullWitness_integrable_joint n hn hη0 hη1 hF hG hFn hGn).indicator
    (hA.preimage measurable_snd)

/-- A measurable trace-class J has a measurable trace-normalized reference;
the inverse at zero is only a total definition, not an asserted normalized state. -/
theorem reference_measurable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : X → HermitianTC H} (hJ : AEStronglyMeasurable J μ) :
    AEStronglyMeasurable (fun x => reference (J x)) μ := by
  exact (traceCLM.continuous.comp_aestronglyMeasurable hJ).aemeasurable.inv.aestronglyMeasurable.smul hJ

end CVQKD.Parallel.ClippingAssembly
