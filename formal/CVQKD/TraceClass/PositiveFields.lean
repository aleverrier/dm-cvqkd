import CVQKD.TraceClass.TraceNormApproximation
import CVQKD.TraceClass.Separable
import CVQKD.VirtualSymmetry.CanonicalComparisonBase
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! Positive operator fields lift from ambient operator-norm strong
measurability to the genuine trace norm by fixed square-root columns.
No completeness instance for `HermitianTC` is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The globally continuous square root of the absolute value agrees with
the positive square root on the positive cone. It supplies a representative
without imposing any condition on exceptional parameter values. -/
theorem aestronglyMeasurable_positive_sqrt {f : X → HermitianTC H}
    (hm : AEStronglyMeasurable (fun x => operator (f x)) μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    AEStronglyMeasurable (fun x => CFC.sqrt (operator (f x))) μ := by
  have hc : Continuous (fun T : H →L[ℂ] H => CFC.sqrt (CFC.abs T)) :=
    CFC.continuousOn_sqrt.comp_continuous CFC.continuous_abs (fun T => CFC.abs_nonneg T)
  apply (hc.comp_aestronglyMeasurable hm).congr
  filter_upwards [hp] with x hx
  rw [CFC.abs_of_nonneg _ ((nonneg_iff_isPositive _).mpr hx)]

theorem aestronglyMeasurable_columnApprox {ι : Type*} (b : HilbertBasis ι ℂ H)
    {f : X → HermitianTC H}
    (hm : AEStronglyMeasurable (fun x => operator (f x)) μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (s : Finset ι) :
    AEStronglyMeasurable (fun x => columnApprox b (f x) s) μ := by
  classical
  have hs := aestronglyMeasurable_positive_sqrt hm hp
  change AEStronglyMeasurable (fun x => ∑ i ∈ s,
    rankOneHermitian (CFC.sqrt (operator (f x)) (b i))) μ
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X => (0 : HermitianTC H)) μ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (continuous_rankOneHermitian.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℂ H (b i)).continuous.comp_aestronglyMeasurable hs)).add ih

/-- Positive actual trace-class fields inherit genuine trace-norm strong
measurability from the complete ambient bounded-operator space. -/
theorem aestronglyMeasurable_of_positive_operator_field [SeparableSpace H]
    {f : X → HermitianTC H}
    (hm : AEStronglyMeasurable (fun x => operator (f x)) μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) : AEStronglyMeasurable f μ := by
  let b := chosenBasis H
  let : Countable (basisIndex H) := hilbertBasis_countable b
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (basisIndex H)))
    (fun s => aestronglyMeasurable_columnApprox b hm hp s)
  exact hp.mono fun _ hx => columnApprox_tendsto b hx

/-- Parameter integration is carried out only in the complete ambient
operators, then lifted back by positivity and square-root columns. -/
theorem aestronglyMeasurable_densityIntegral_right [SeparableSpace H]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → HermitianTC H}
    (hm : AEStronglyMeasurable f (μ.prod ν))
    (hi : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, Positive (f (x,y))) :
    AEStronglyMeasurable (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  apply aestronglyMeasurable_of_positive_operator_field
  · have ha := (operatorCLM.continuous.comp_aestronglyMeasurable hm).integral_prod_right'
    apply ha.congr
    filter_upwards [hi, hp] with x hx hpx
    exact (densityIntegral_operator hx hpx).symm
  · filter_upwards [hi, hp] with x hx hpx
    exact densityIntegral_positive hx hpx

end CVQKD.TraceClass.HermitianTC
