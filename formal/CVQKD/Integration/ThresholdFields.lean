import CVQKD.Integration.ThermalLosses
import CVQKD.Parallel.Probability.ConfidenceTopology
import CVQKD.Parallel.ClippingAssembly.Family

/-! Measurable physical thresholds and the exact original domination exponent.
All definitions use total scalar functions; no exceptional covariance is logged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter
namespace CVQKD.Integration
open CVQKD.Components CVQKD.Parallel.Probability CVQKD.Parallel.ClippingAssembly
open CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry

/-- Measurability is global, including the default invalid-parameter region. -/
theorem actual_covariance_measurable :
    Measurable aliceVariance ∧ Measurable bobVariance ∧ Measurable recordedCorrelation := by
  let : SecondCountableTopology ParameterMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have hl : Measurable leftCovariance :=
    CVQKD.Resolution.measurable_matrix_inverse.comp
      (show Continuous (fun Λ : ParameterMatrix => 1 - Λ * Λ.conjTranspose) by fun_prop).measurable
  have hr : Measurable rightCovariance :=
    CVQKD.Resolution.measurable_matrix_inverse.comp
      (show Continuous (fun Λ : ParameterMatrix => 1 - Λ.conjTranspose * Λ) by fun_prop).measurable
  have hc : Measurable crossCovariance := hl.mul measurable_id
  constructor
  · unfold aliceVariance; fun_prop
  constructor
  · unfold bobVariance; fun_prop
  · unfold recordedCorrelation; fun_prop

theorem measurable_thermalEntropy : Measurable thermalEntropy := by
  unfold thermalEntropy
  fun_prop

theorem actual_ratios_measurable :
    Measurable unconditionalFirstRatio ∧ Measurable unconditionalSecondRatio ∧
      Measurable conditionalRatio := by
  obtain ⟨ha,hb,hc⟩ := actual_covariance_measurable
  have hA : Measurable quantumA := by unfold quantumA; fun_prop
  have hB : Measurable quantumB := by unfold quantumB; fun_prop
  have hC : Measurable correlationAmplitude := by unfold correlationAmplitude; fun_prop
  have hD : Measurable spectralDiscriminant := by unfold spectralDiscriminant; fun_prop
  constructor
  · unfold unconditionalFirstRatio thermalRatio symplecticFirst; fun_prop
  constructor
  · unfold unconditionalSecondRatio thermalRatio symplecticSecond; fun_prop
  · unfold conditionalRatio schurVariance; fun_prop

theorem actual_thresholds_measurable (n : ℕ) (t : ℝ) :
    Measurable (fun Λ => actualLowerThreshold n Λ t) ∧
      Measurable (fun Λ => actualUpperThreshold n Λ t) := by
  obtain ⟨h1,h2,hc⟩ := actual_ratios_measurable
  have hS : Measurable (fun Λ => ∑ j, thermalEntropy (actualThermalRatios Λ j)) := by
    simp only [Fin.sum_univ_two, actualThermalRatios, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (measurable_thermalEntropy.comp h1).add (measurable_thermalEntropy.comp h2)
  have hSc := measurable_thermalEntropy.comp hc
  constructor
  · unfold actualLowerThreshold; fun_prop
  · unfold actualUpperThreshold; fun_prop

theorem actualLowerThreshold_le_one (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {t : ℝ} (ht : 0 < t) :
    actualLowerThreshold n Λ t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hS : 0 ≤ ∑ j, thermalEntropy (actualThermalRatios Λ j) :=
    Finset.sum_nonneg (fun j _ => thermalEntropy_nonneg
      (actualThermalRatios_nonneg Λ hΛ j) (actualThermalRatios_lt_one Λ hΛ j))
  have hnS := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hS
  nlinarith [Real.sqrt_nonneg ((n : ℝ)*t)]

/-- Gaussian-weighted conditional loss, with a proved integrable integrand. -/
theorem actual_weighted_conditional_loss_le (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    (∫ y, gaussianDensity n (bobVariance Λ) y *
      filterLoss (upperClipFilter (actualUpperThreshold n Λ t) (bobConditional n Λ y))
        (bobConditional n Λ y)) ≤ Real.exp (-t) := by
  have hb : 0 < actualUpperThreshold n Λ t := Real.exp_pos _
  have hs : 0 < bobVariance Λ := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hG : AEStronglyMeasurable (fun y => upperClipFilter (actualUpperThreshold n Λ t)
      (bobConditional n Λ y)) volume :=
    clipping_G_measurable aestronglyMeasurable_const
      (bobConditional_aestronglyMeasurable n hn Λ hΛ) (Eventually.of_forall fun _ => hb)
      (Eventually.of_forall (bobConditional_positive n hn Λ hΛ))
      (Eventually.of_forall (bobConditional_trace n hn Λ hΛ))
  have hGn (y : Outcome n) : ‖upperClipFilter (actualUpperThreshold n Λ t)
      (bobConditional n Λ y)‖ ≤ 1 :=
    positiveContraction_norm_le _ (clipping_G_contraction hb _).1 (clipping_G_contraction hb _).2
  have hi := weightedConditionalLoss_integrable n hn Λ hΛ hG hGn
  calc
    _ ≤ ∫ y, gaussianDensity n (bobVariance Λ) y * Real.exp (-t) := by
      apply integral_mono hi ((integrable_gaussianDensity n hs).mul_const _)
      intro y
      exact mul_le_mul_of_nonneg_left (actual_bob_upper_filterLoss_le n hn Λ hΛ y ht)
        (gaussianDensity_nonneg n hs y)
    _ = Real.exp (-t) := by rw [integral_mul_const, integral_gaussianDensity n hs, one_mul]

/-- The prescribed exponent in bits. -/
def certificateExponent (n : ℕ) (chiBar t : ℝ) : ℝ :=
  n * chiBar + (4 * Real.sqrt (n*t) + t) / Real.log 2

/-- The prescribed unhalved error, with no change to either constant. -/
def certificateError (t u : ℝ) : ℝ := 4 * Real.exp (-t / 2) + 12 * Real.exp (-u)

theorem actual_threshold_ratio_le (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (chiBar t : ℝ)
    (hchi : componentCovarianceHolevoBits Λ ≤ chiBar) :
    actualUpperThreshold n Λ t / actualLowerThreshold n Λ t ≤
      (2 : ℝ) ^ certificateExponent n chiBar t := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd := component_thermalEntropy_difference_schur Λ hΛ
  have hS : (∑ j, thermalEntropy (actualThermalRatios Λ j)) -
      thermalEntropy (conditionalRatio Λ) = componentCovarianceHolevoBits Λ * Real.log 2 := by
    apply (div_eq_iff hln.ne').mp
    simpa only [Fin.sum_univ_two, actualThermalRatios, Matrix.cons_val_zero,
      Matrix.cons_val_one, unconditionalFirstRatio, unconditionalSecondRatio, conditionalRatio] using hd
  rw [actualUpperThreshold, actualLowerThreshold, ← Real.exp_sub,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hc := mul_le_mul_of_nonneg_left hchi (Nat.cast_nonneg (α := ℝ) n)
  have he : Real.log 2 * certificateExponent n chiBar t =
      n * chiBar * Real.log 2 + 4 * Real.sqrt (n*t) + t := by
    unfold certificateExponent
    field_simp
    ring
  rw [he]
  nlinarith

end CVQKD.Integration
