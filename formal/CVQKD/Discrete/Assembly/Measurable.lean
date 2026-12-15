import CVQKD.Discrete.Assembly.Wave
import CVQKD.Integration.ThresholdFields
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

open MeasureTheory.Measure CVQKD.Integration

def Wave.Meas (μ : Measure X) (F : X → Wave n) :=
  AEStronglyMeasurable (fun p : X × Outcome n => F p.1 p.2) (μ.prod volume)

theorem Wave.row [SFinite μ] {F : X → Wave n} (hf : Wave.Meas μ F)
    (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n) (r : Words n m) :
    AEStronglyMeasurable
      (fun p : X × Outcome n => rotatedRow L U (F p.1) r p.2) (μ.prod volume) := by
  have ht := (MeasurePreserving.id μ).prod (outcomeAction_measurePreserving n U)
  have he := (show AEStronglyMeasurable (fun p : X × Outcome n => F p.1 p.2) (μ.prod volume)
    from hf).comp_quasiMeasurePreserving ht.quasiMeasurePreserving
  exact (continuous_id.clm_apply continuous_const :
    Continuous (fun W : Space (Fin n) →L[ℂ] CanonicalCopy n =>
      W (star (secondQuantizationEquiv U (aliceSample L r))))).comp_aestronglyMeasurable he

theorem Wave.diff {F G : X → Wave n} (hf : Wave.Meas μ F) (hg : Wave.Meas μ G) :
    Wave.Meas μ (fun x => F x - G x) :=
  AEStronglyMeasurable.sub hf hg

variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem original_meas : Wave.Meas (normalizedMeasure n η) (originalWave n) := by
  let _ := normalizedMeasure_probability n hn h0 h1
  have ht := measurable_gaussianDensity_comp n actual_covariance_measurable.2.1
  have hs : Measurable (fun p : ParameterMatrix × Outcome n => bobFactor p.1 p.2) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_const (a := Real.pi^n)).mul ht).sqrt
  exact hs.aestronglyMeasurable.smul (bobAmplitude_joint hn h0 h1)

theorem protected_meas {R : ℝ} (hR : 0 < R) :
    Wave.Meas (normalizedMeasure n η) (filteredWave n R) := by
  let _ := normalizedMeasure_probability n hn h0 h1
  have ht := measurable_gaussianDensity_comp n actual_covariance_measurable.2.1
  have hs : Measurable (fun p : ParameterMatrix × Outcome n => bobFactor p.1 p.2) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_const (a := Real.pi^n)).mul ht).sqrt
  exact hs.aestronglyMeasurable.smul (bobFilter_joint hn h0 h1
    (R := fun _ => R) aestronglyMeasurable_const (Eventually.of_forall fun _ => hR))

end CVQKD.Discrete
