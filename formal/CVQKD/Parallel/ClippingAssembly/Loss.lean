import CVQKD.Parallel.ClippingAssembly.Gentle
import CVQKD.TraceClass.PositiveSeries
import CVQKD.VirtualSymmetry.CompressionIntegral
import CVQKD.Continuous.IntegratedBound

/-! Positive square-root loss and integral transport. All trace-class
integrals use the existing positive density integral in complete ambient
operators; completeness of the trace-class subtype is never assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lost trace under a bounded filter, before acceptance. -/
def filterLoss (A : H →L[ℂ] H) (T : HermitianTC H) : ℝ :=
  realTrace T - realTrace (sandwichMap A T)

/-- The positive square root used to pair a contraction defect with a state. -/
def defectRoot (A : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (1 - A ^ 2)

theorem trace_mono {T S : HermitianTC H} (h : operator T ≤ operator S) :
    realTrace T ≤ realTrace S := by
  have hp := ((operator_le_iff_positive_sub T S).mp h).trace_nonneg
  simpa only [map_sub, sub_nonneg] using hp

theorem sandwich_mono (A : H →L[ℂ] H) {T S : HermitianTC H}
    (h : operator T ≤ operator S) :
    operator (sandwichMap A T) ≤ operator (sandwichMap A S) :=
  positiveMap_operator_mono (sandwichMap A) (fun _ hp => sandwichMap_positive A hp) h

theorem positiveContraction_norm_le (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) : ‖A‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg A h0).mpr h1

theorem positiveContraction_sq_le_one (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) : A ^ 2 ≤ 1 := by
  simpa using CStarAlgebra.pow_antitone h0 h1 (show 0 ≤ 2 by decide)

theorem norm_sq_apply_selfAdjoint (A : H →L[ℂ] H)
    (hA : A.adjoint = A) (v : H) :
    ‖A v‖ ^ 2 = (inner ℂ v ((A ^ 2) v)).re := by
  change _ = (inner ℂ v (A (A v))).re
  calc
    _ = (inner ℂ v (A.adjoint (A v))).re := by
      rw [adjoint_inner_right]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (A v)
    _ = _ := by rw [hA]

set_option maxHeartbeats 800000 in
theorem defectRoot_energy (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) (v : H) :
    ‖defectRoot A v‖ ^ 2 = ‖v‖ ^ 2 - ‖A v‖ ^ 2 := by
  have hA := (nonneg_iff_isPositive A).mp h0
  have hR : 0 ≤ 1 - A ^ 2 := sub_nonneg.mpr (positiveContraction_sq_le_one A h0 h1)
  have hK : (defectRoot A).adjoint = defectRoot A :=
    ((nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg _)).isSymmetric.clm_adjoint_eq
  have hK2 : (defectRoot A) ^ 2 = 1 - A ^ 2 := by
    exact (pow_two _).trans (CFC.sqrt_mul_sqrt_self _ hR)
  rw [norm_sq_apply_selfAdjoint _ hK, hK2]
  simp only [sub_apply, inner_sub_right, Complex.sub_re]
  change (inner ℂ v v).re - (inner ℂ v ((A ^ 2) v)).re = _
  have hv : (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [hv, ← norm_sq_apply_selfAdjoint A hA.isSymmetric.clm_adjoint_eq]

/-- Lost trace is exactly a positive square-root sandwich. This identity
uses fixed Hilbert-basis columns, not any spectral-loss sum. -/
theorem filterLoss_eq_positive_pair (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) {T : HermitianTC H} (hT : Positive T) :
    filterLoss A T = realTrace (sandwichMap (defectRoot A) T) := by
  let b := chosenBasis H
  have h := (positive_hasSum_sqrt_columns b hT).sub (positive_hasSum_sandwich_trace b hT A)
  have hk := positive_hasSum_sandwich_trace b hT (defectRoot A)
  exact h.unique (hk.congr_fun fun i => (defectRoot_energy A h0 h1 _).symm)

theorem filterLoss_nonneg (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) {T : HermitianTC H} (hT : Positive T) :
    0 ≤ filterLoss A T := by
  rw [filterLoss_eq_positive_pair A h0 h1 hT]
  exact (sandwichMap_positive _ hT).trace_nonneg

theorem filterLoss_le_trace (A : H →L[ℂ] H) {T : HermitianTC H} (hT : Positive T) :
    filterLoss A T ≤ realTrace T :=
  sub_le_self _ (sandwichMap_positive A hT).trace_nonneg

/-- Order comparison for loss uses the positive square-root sandwich.
There is no commutation hypothesis between `A` and either state. -/
theorem filterLoss_mono (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) {T S : HermitianTC H}
    (hT : Positive T) (hS : Positive S) (hTS : operator T ≤ operator S) :
    filterLoss A T ≤ filterLoss A S := by
  rw [filterLoss_eq_positive_pair A h0 h1 hT, filterLoss_eq_positive_pair A h0 h1 hS]
  exact trace_mono (sandwich_mono (defectRoot A) hTS)

@[simp] theorem filterLoss_smul (A : H →L[ℂ] H) (c : ℝ) (T : HermitianTC H) :
    filterLoss A (c • T) = c * filterLoss A T := by
  simp only [filterLoss, map_smul, smul_eq_mul, mul_sub]

/-- Gentle disturbance stated entirely in the actual trace-class data. -/
theorem gentle_of_rankOne (A : H →L[ℂ] H) (h0 : 0 ≤ A) (h1 : A ≤ 1)
    {T : HermitianTC H} (hT : ∃ v : H, T = rankOneHermitian v) :
    ‖T - sandwichMap A T‖ ≤ 2 * Real.sqrt (realTrace T * filterLoss A T) := by
  obtain ⟨v, rfl⟩ := hT
  simpa only [filterLoss, sandwichMap_rankOneHermitian, rankOneHermitian_trace] using
    rankOne_positiveContraction_gentle A h0 h1 v

theorem rankOne_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (v : H) :
    ∃ w : H, c • rankOneHermitian v = rankOneHermitian w := by
  refine ⟨(Real.sqrt c : ℂ) • v, ?_⟩
  rw [rankOneHermitian_smul_complex, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hc]

section Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Variable bounded sandwiches are strongly measurable in trace norm. -/
theorem sandwichField_measurable {A : X → H →L[ℂ] H} {f : X → HermitianTC H}
    (hA : AEStronglyMeasurable A μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => sandwichMap (A x) (f x)) μ :=
  continuous_sandwichMap_joint.comp_aestronglyMeasurable (hA.prodMk hf)

/-- Contraction domination proves integrability, including infinite record
measure spaces. No integrable reciprocal threshold is required. -/
theorem sandwichField_integrable {A : X → H →L[ℂ] H} {f : X → HermitianTC H}
    (hA : AEStronglyMeasurable A μ) (hf : Integrable f μ)
    (hAn : ∀ᵐ x ∂μ, ‖A x‖ ≤ 1) :
    Integrable (fun x => sandwichMap (A x) (f x)) μ := by
  apply hf.norm.mono' (sandwichField_measurable hA hf.aestronglyMeasurable)
  exact hAn.mono fun x hx => sandwichMap_contraction (A x) hx (f x)

theorem filterLoss_integrable {A : X → H →L[ℂ] H} {f : X → HermitianTC H}
    (hf : Integrable f μ) (hAf : Integrable (fun x => sandwichMap (A x) (f x)) μ) :
    Integrable (fun x => filterLoss (A x) (f x)) μ :=
  (traceCLM.integrable_comp hf).sub (traceCLM.integrable_comp hAf)

/-- Fixed-filter loss commutes with positive density integration. -/
theorem filterLoss_densityIntegral [SeparableSpace H]
    (A : H →L[ℂ] H) {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    filterLoss A (densityIntegral f μ) = ∫ x, filterLoss A (f x) ∂μ := by
  have hi : Integrable (fun x => sandwichMap A (f x)) μ := (sandwichCLM A).integrable_comp hf
  rw [filterLoss, densityIntegral_trace hf hp, sandwich_densityIntegral A hf hp,
    densityIntegral_trace hi (hp.mono fun _ hx => sandwichMap_positive A hx)]
  exact (integral_sub (traceCLM.integrable_comp hf)
    (traceCLM.integrable_comp ((sandwichCLM A).integrable_comp hf))).symm

/-- A variable positive-contraction filter has integrated disturbance at
most twice the square root of its integrated loss, with genuine local mass. -/
theorem integrated_gentle {A : X → H →L[ℂ] H} {f : X → HermitianTC H} {ε : ℝ}
    (hA : AEStronglyMeasurable A μ) (hf : Integrable f μ)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ A x) (h1 : ∀ᵐ x ∂μ, A x ≤ 1)
    (hp : ∀ᵐ x ∂μ, Positive (f x))
    (hr : ∀ᵐ x ∂μ, ∃ v : H, f x = rankOneHermitian v)
    (hm : (∫ x, realTrace (f x) ∂μ) ≤ 1)
    (hl : (∫ x, filterLoss (A x) (f x) ∂μ) ≤ ε) :
    Integrable (fun x => ‖f x - sandwichMap (A x) (f x)‖) μ ∧
      (∫ x, ‖f x - sandwichMap (A x) (f x)‖ ∂μ) ≤ 2 * Real.sqrt ε := by
  have hi := sandwichField_integrable hA hf ((h0.and h1).mono fun x hx =>
    positiveContraction_norm_le (A x) hx.1 hx.2)
  have hlocal : ∀ᵐ x ∂μ, ‖f x - sandwichMap (A x) (f x)‖ ≤
      2 * Real.sqrt (realTrace (f x) * filterLoss (A x) (f x)) := by
    filter_upwards [h0, h1, hr] with x hx0 hx1 hxr
    exact gentle_of_rankOne (A x) hx0 hx1 hxr
  have hl0 : ∀ᵐ x ∂μ, 0 ≤ filterLoss (A x) (f x) := by
    filter_upwards [h0, h1, hp] with x hx0 hx1 hxp
    exact filterLoss_nonneg (A x) hx0 hx1 hxp
  simpa only [one_mul, Pi.sub_apply] using CVQKD.Continuous.integrated_disturbance_bound
    (f := fun x => ‖f x - sandwichMap (A x) (f x)‖)
    (c := 1) (δ := ε) (traceCLM.integrable_comp hf) (filterLoss_integrable hf hi)
    (hp.mono fun _ hx => hx.trace_nonneg) hl0
    (hf.sub hi).norm.aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_nonneg _) hlocal hm (by simpa using hl)

end Integral
end CVQKD.Parallel.ClippingAssembly
