import CVQKD.Integration.ClippingLossBridge

/-! Actual finite-copy operator filter losses at the original natural-log
thermal thresholds. All occupation indices and vacuum factors are retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.Integration
open CVQKD.Components CVQKD.Parallel.Probability CVQKD.Parallel.ClippingAssembly
open CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Heterodyne

/-- Only a relabelling of all two-mode occupation indices. -/
def pairedOccupationEquiv (n : ℕ) : (Fin n → ℕ × ℕ) ≃ (Fin n × Fin 2 → ℕ) where
  toFun k i := ![(k i.1).1, (k i.1).2] i.2
  invFun k i := (k (i,0), k (i,1))
  left_inv k := by funext i; simp
  right_inv k := by
    funext i
    rcases i with ⟨i,j⟩
    fin_cases j <;> simp

/-- Scalar ratios taken from the actual marginal covariance. -/
def actualThermalRatios (Λ : ParameterMatrix) : Fin 2 → ℝ :=
  ![unconditionalFirstRatio Λ, unconditionalSecondRatio Λ]

theorem actualThermalRatios_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : ∀ j, 0 ≤ actualThermalRatios Λ j := by
  intro j
  fin_cases j
  · exact unconditionalFirstRatio_nonneg Λ hΛ
  · exact unconditionalSecondRatio_nonneg Λ hΛ

theorem actualThermalRatios_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : ∀ j, actualThermalRatios Λ j < 1 := by
  intro j
  fin_cases j
  · exact unconditionalFirstRatio_lt_one Λ hΛ
  · exact unconditionalSecondRatio_lt_one Λ hΛ

theorem actual_unconditional_weight_reindex (n : ℕ) (Λ : ParameterMatrix)
    (k : Fin n → ℕ × ℕ) :
    thermalRawProductWeight (repeatedThermalRatios n (actualThermalRatios Λ))
      (pairedOccupationEquiv n k) = finiteUnconditionalWeight n Λ k := by
  simp only [thermalRawProductWeight, Fintype.prod_prod_type, repeatedThermalRatios,
    Fin.prod_univ_two, actualThermalRatios, pairedOccupationEquiv, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    finiteUnconditionalWeight, unconditionalWeight, twoModeThermalWeight_eq]

/-- The original lower threshold, before conversion of natural entropy to bits. -/
def actualLowerThreshold (n : ℕ) (Λ : ParameterMatrix) (t : ℝ) : ℝ :=
  Real.exp (-n * (∑ j, thermalEntropy (actualThermalRatios Λ j)) -
    2 * Real.sqrt (n*t) - t)

/-- The original conditional upper threshold. -/
def actualUpperThreshold (n : ℕ) (Λ : ParameterMatrix) (t : ℝ) : ℝ :=
  Real.exp (-n * thermalEntropy (conditionalRatio Λ) + 2 * Real.sqrt (n*t))

theorem actual_unconditional_small_weight_sum (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    (∑' k, if finiteUnconditionalWeight n Λ k < actualLowerThreshold n Λ t
      then finiteUnconditionalWeight n Λ k else 0) ≤ Real.exp (-t) := by
  have h := thermal_two_factor_small_weight_sum hn (actualThermalRatios Λ)
    (actualThermalRatios_nonneg Λ hΛ) (actualThermalRatios_lt_one Λ hΛ) ht
  have he := (pairedOccupationEquiv n).tsum_eq (fun k =>
    if thermalRawProductWeight (repeatedThermalRatios n (actualThermalRatios Λ)) k <
      actualLowerThreshold n Λ t then
      thermalRawProductWeight (repeatedThermalRatios n (actualThermalRatios Λ)) k else 0)
  simp only [actual_unconditional_weight_reindex] at he
  rw [he]
  exact h

theorem actual_unconditional_event_summable (n : ℕ)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (α : ℝ) :
    Summable (fun k => if finiteUnconditionalWeight n Λ k < α
      then finiteUnconditionalWeight n Λ k else 0) := by
  have hs := thermalRawProduct_event_summable
    (repeatedThermalRatios n (actualThermalRatios Λ))
    (fun i => actualThermalRatios_nonneg Λ hΛ i.2)
    (fun i => actualThermalRatios_lt_one Λ hΛ i.2) (fun w => w < α)
  have he := (pairedOccupationEquiv n).summable_iff.mpr hs
  simpa only [Function.comp_def, actual_unconditional_weight_reindex] using he

theorem actual_eve_lower_filterLoss_le (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    filterLoss (lowerClipFilter (actualLowerThreshold n Λ t) (eveMarginal n Λ))
      (eveMarginal n Λ) ≤ Real.exp (-t) := by
  exact (lower_filterLoss_le_tail (eveMarginal_positive n hn Λ hΛ)
    (finiteUnconditionalWeight n Λ) (finiteUnconditionalWeight_nonneg n Λ hΛ)
    (eveMarginal_clippingLosses n hn Λ hΛ) (Real.exp_pos _)
    (actual_unconditional_event_summable n Λ hΛ _)).trans
      (actual_unconditional_small_weight_sum n hn Λ hΛ ht)

/-- The one-factor tail is no larger at the manuscript's d=2 threshold. -/
theorem actual_conditional_large_weight_sum (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    (∑' k, if actualUpperThreshold n Λ t < finiteConditionalWeight n Λ k
      then finiteConditionalWeight n Λ k else 0) ≤ Real.exp (-t) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r : Fin n → ℝ := fun _ => conditionalRatio Λ
  have hr0 : ∀ i, 0 ≤ r i := fun _ => conditionalRatio_nonneg Λ hΛ
  have hr1 : ∀ i, r i < 1 := fun _ => conditionalRatio_lt_one Λ hΛ
  have he : thermalProductEntropy r = n * thermalEntropy (conditionalRatio Λ) := by
    simp [thermalProductEntropy, r]
  have hsqrt : Real.sqrt (2 * (Fintype.card (Fin n) : ℝ) * t) ≤ 2 * Real.sqrt (n*t) := by
    rw [← sqrt_two_thermal_copies n t]
    apply Real.sqrt_le_sqrt
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hthreshold : Real.exp (-thermalProductEntropy r +
      Real.sqrt (2 * (Fintype.card (Fin n) : ℝ) * t)) ≤ actualUpperThreshold n Λ t := by
    apply Real.exp_le_exp.mpr
    rw [he]
    linarith
  have hs1 := thermalRawProduct_event_summable r hr0 hr1
    (fun w => actualUpperThreshold n Λ t < w)
  have hs2 := thermalRawProduct_event_summable r hr0 hr1
    (fun w => Real.exp (-thermalProductEntropy r +
      Real.sqrt (2 * (Fintype.card (Fin n) : ℝ) * t)) < w)
  have hle : (∑' k, if actualUpperThreshold n Λ t < thermalRawProductWeight r k
      then thermalRawProductWeight r k else 0) ≤
      ∑' k, if Real.exp (-thermalProductEntropy r +
        Real.sqrt (2 * (Fintype.card (Fin n) : ℝ) * t)) < thermalRawProductWeight r k
        then thermalRawProductWeight r k else 0 := by
    apply Summable.tsum_le_tsum _ hs1 hs2
    intro k
    by_cases hk : actualUpperThreshold n Λ t < thermalRawProductWeight r k
    · simp only [if_pos hk, if_pos (lt_of_le_of_lt hthreshold hk), le_refl]
    · simp only [if_neg hk]
      split_ifs
      · exact thermalRawProductWeight_nonneg r hr0 hr1 k
      · exact le_rfl
  exact hle.trans (thermal_large_weight_sum r hr0 hr1 ht)

theorem actual_bob_upper_filterLoss_le (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n)
    {t : ℝ} (ht : 0 < t) :
    filterLoss (upperClipFilter (actualUpperThreshold n Λ t) (bobConditional n Λ y))
      (bobConditional n Λ y) ≤ Real.exp (-t) := by
  have hs := thermalRawProduct_event_summable (fun _ : Fin n => conditionalRatio Λ)
    (fun _ => conditionalRatio_nonneg Λ hΛ) (fun _ => conditionalRatio_lt_one Λ hΛ)
    (fun w => actualUpperThreshold n Λ t < w)
  exact (upper_filterLoss_le_tail (bobConditional_positive n hn Λ hΛ y)
    (finiteConditionalWeight n Λ) (finiteConditionalWeight_nonneg n Λ hΛ)
    (bobConditional_clippingLosses n hn Λ hΛ y) (Real.exp_pos _) hs).trans
      (actual_conditional_large_weight_sum n hn Λ hΛ ht)

end CVQKD.Integration
