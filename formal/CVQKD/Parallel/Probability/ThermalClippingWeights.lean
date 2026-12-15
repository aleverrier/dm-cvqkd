import CVQKD.Parallel.Probability.ThermalProduct

/-! Strict scalar small-weight and large-weight sums. Zero-weight occupations
are included only in weighted sums and never logged as sampled outcomes. -/
noncomputable section
open scoped BigOperators
namespace CVQKD.Parallel.Probability
open CVQKD.Components

/-- Literal product weights on all occupation indices, including zero weights. -/
def thermalRawProductWeight {ι : Type*} [Fintype ι] (r : ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∏ i, thermalWeight (r i) (k i)

theorem thermalRawProductWeight_nonneg {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (k : ι → ℕ) :
    0 ≤ thermalRawProductWeight r k :=
  Finset.prod_nonneg (fun i _hi => thermalWeight_nonneg (hr0 i) (hr1 i) (k i))

theorem thermalRawProductWeight_hasSum {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) :
    HasSum (thermalRawProductWeight r) 1 := by
  have h := hasSum_finite_product (fun _ : ι => ℕ)
    (fun i k => thermalWeight (r i) k) (fun _ => (1 : ℝ))
    (fun i => thermalWeight_hasSum (hr0 i) (hr1 i))
    (fun i k => thermalWeight_nonneg (hr0 i) (hr1 i) k)
  simpa only [thermalRawProductWeight, Finset.prod_const_one] using! h

/-- Every threshold/event sum is genuinely summable; no totalized divergent
`tsum` is used as a probability. -/
theorem thermalRawProduct_event_summable {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (P : ℝ → Prop) [DecidablePred P] :
    Summable (fun k : ι → ℕ => if P (thermalRawProductWeight r k)
      then thermalRawProductWeight r k else 0) := by
  apply Summable.of_nonneg_of_le _ _ (thermalRawProductWeight_hasSum r hr0 hr1).summable
  · intro k
    split_ifs
    · exact thermalRawProductWeight_nonneg r hr0 hr1 k
    · exact le_rfl
  · intro k
    split_ifs
    · exact le_rfl
    · exact thermalRawProductWeight_nonneg r hr0 hr1 k

/-- Removing all zero-weight occupations preserves every weighted event sum. -/
theorem thermal_weighted_event_support_eq {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (P : ℝ → Prop) [DecidablePred P] :
    (∑' k : ThermalProductSupport r, if P (thermalProductWeight r k)
      then thermalProductWeight r k else 0) =
    (∑' k : ι → ℕ, if P (thermalRawProductWeight r k)
      then thermalRawProductWeight r k else 0) := by
  classical
  let e : ThermalProductSupport r → (ι → ℕ) := fun k i => (k i).val
  have he : Function.Injective e := by
    intro a b hab
    funext i
    exact Subtype.ext (congrFun hab i)
  change (∑' k, if P (thermalRawProductWeight r (e k))
      then thermalRawProductWeight r (e k) else 0) = _
  apply he.tsum_eq (f := fun k : ι → ℕ =>
    if P (thermalRawProductWeight r k) then thermalRawProductWeight r k else 0)
  intro k hk
  have hw : thermalRawProductWeight r k ≠ 0 := by
    intro hz
    exact hk (by simp [hz])
  have hi (i : ι) : 0 < thermalWeight (r i) (k i) := by
    exact lt_of_le_of_ne (thermalWeight_nonneg (hr0 i) (hr1 i) (k i))
      (Ne.symm ((Finset.prod_ne_zero_iff.mp hw) i (Finset.mem_univ i)))
  exact ⟨fun i => ⟨k i, hi i⟩, rfl⟩

theorem thermal_small_weight_event {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) (a : ℝ) :
    thermalProductWeight r k < Real.exp (-thermalProductEntropy r - a) ↔
      a < thermalProductCentered r k := by
  rw [← Real.log_lt_log_iff (thermalProductWeight_pos r k) (Real.exp_pos _), Real.log_exp]
  have h := thermalProductSurprisal_eq_neg_log r k
  dsimp [thermalProductCentered]
  constructor <;> intro hh <;> linarith

theorem thermal_large_weight_event {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) (a : ℝ) :
    Real.exp (-thermalProductEntropy r + a) < thermalProductWeight r k ↔
      thermalProductCentered r k < -a := by
  rw [← Real.log_lt_log_iff (Real.exp_pos _) (thermalProductWeight_pos r k), Real.log_exp]
  have h := thermalProductSurprisal_eq_neg_log r k
  dsimp [thermalProductCentered]
  constructor <;> intro hh <;> linarith

/-- Strict small-weight sum for any nonempty finite thermal product. -/
theorem thermal_small_weight_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ι → ℕ,
      if thermalRawProductWeight r k <
        Real.exp (-thermalProductEntropy r - (Real.sqrt (2 * (Fintype.card ι : ℝ) * t) + t))
      then thermalRawProductWeight r k else 0) ≤ Real.exp (-t) := by
  rw [← thermal_weighted_event_support_eq r hr0 hr1
    (fun w => w < Real.exp (-thermalProductEntropy r -
      (Real.sqrt (2 * (Fintype.card ι : ℝ) * t) + t)))]
  simpa only [thermal_small_weight_event] using thermalProduct_upper_tail r hr0 hr1 ht

/-- Strict large-weight sum for any nonempty finite thermal product. -/
theorem thermal_large_weight_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ι → ℕ,
      if Real.exp (-thermalProductEntropy r + Real.sqrt (2 * (Fintype.card ι : ℝ) * t)) <
        thermalRawProductWeight r k
      then thermalRawProductWeight r k else 0) ≤ Real.exp (-t) := by
  rw [← thermal_weighted_event_support_eq r hr0 hr1
    (fun w => Real.exp (-thermalProductEntropy r + Real.sqrt (2 * (Fintype.card ι : ℝ) * t)) < w)]
  simpa only [thermal_large_weight_event] using thermalProduct_lower_tail r hr0 hr1 ht

theorem sqrt_two_thermal_copies (n : ℕ) (t : ℝ) :
    Real.sqrt (2 * (Fintype.card (Fin n × Fin 2) : ℝ) * t) = 2 * Real.sqrt (n * t) := by
  have h : 2 * (Fintype.card (Fin n × Fin 2) : ℝ) * t = 4 * (n * t) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- The required d=2 strict small-weight bound at α=exp(-nS-2√(nt)-t). -/
theorem thermal_two_factor_small_weight_sum {n : ℕ} (hn : 0 < n)
    (r : Fin 2 → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : Fin n × Fin 2 → ℕ,
      if thermalRawProductWeight (repeatedThermalRatios n r) k <
        Real.exp (-n * (∑ j, thermalEntropy (r j)) - 2 * Real.sqrt (n * t) - t)
      then thermalRawProductWeight (repeatedThermalRatios n r) k else 0) ≤ Real.exp (-t) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := thermal_small_weight_sum (repeatedThermalRatios n r) (fun i => hr0 i.2)
    (fun i => hr1 i.2) ht
  simpa only [repeatedThermal_entropy, sqrt_two_thermal_copies, neg_mul, sub_add_eq_sub_sub] using! h

/-- The required d=2 strict large-weight bound at β=exp(-nS+2√(nt)). -/
theorem thermal_two_factor_large_weight_sum {n : ℕ} (hn : 0 < n)
    (r : Fin 2 → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : Fin n × Fin 2 → ℕ,
      if Real.exp (-n * (∑ j, thermalEntropy (r j)) + 2 * Real.sqrt (n * t)) <
        thermalRawProductWeight (repeatedThermalRatios n r) k
      then thermalRawProductWeight (repeatedThermalRatios n r) k else 0) ≤ Real.exp (-t) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := thermal_large_weight_sum (repeatedThermalRatios n r) (fun i => hr0 i.2)
    (fun i => hr1 i.2) ht
  simpa only [repeatedThermal_entropy, sqrt_two_thermal_copies, neg_mul] using! h

/-- Pad a single thermal factor by one deterministic vacuum factor. -/
def vacuumPaddedRatios (r : ℝ) : Fin 2 → ℝ := ![r, 0]

def vacuumPaddedOccupation {n : ℕ} (k : Fin n → ℕ) : Fin n × Fin 2 → ℕ :=
  fun i => if i.2 = 0 then k i.1 else 0

@[simp] theorem vacuumPaddedRatios_entropy (r : ℝ) :
    (∑ j, thermalEntropy (vacuumPaddedRatios r j)) = thermalEntropy r := by
  simp [vacuumPaddedRatios, Fin.sum_univ_two]

/-- The occupied padded weight is literally the original one-factor weight. -/
theorem vacuumPaddedOccupation_weight (n : ℕ) (r : ℝ) (k : Fin n → ℕ) :
    thermalRawProductWeight (repeatedThermalRatios n (vacuumPaddedRatios r))
      (vacuumPaddedOccupation k) = ∏ i, thermalWeight r (k i) := by
  simp [thermalRawProductWeight, repeatedThermalRatios, vacuumPaddedRatios,
    vacuumPaddedOccupation, Fintype.prod_prod_type, Fin.prod_univ_two, thermalWeight]

theorem repeatedThermal_vacuum_entropy (n : ℕ) (r : ℝ) :
    thermalProductEntropy (repeatedThermalRatios n (vacuumPaddedRatios r)) =
      n * thermalEntropy r := by
  rw [repeatedThermal_entropy, vacuumPaddedRatios_entropy]

/-- One thermal factor padded by vacuum satisfies the same d=2 small-weight bound. -/
theorem thermal_vacuum_padded_small_weight_sum {n : ℕ} (hn : 0 < n)
    {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : 0 < t) :
    (∑' k : Fin n × Fin 2 → ℕ,
      if thermalRawProductWeight (repeatedThermalRatios n (vacuumPaddedRatios r)) k <
        Real.exp (-n * thermalEntropy r - 2 * Real.sqrt (n * t) - t)
      then thermalRawProductWeight (repeatedThermalRatios n (vacuumPaddedRatios r)) k else 0) ≤
      Real.exp (-t) := by
  have hp0 : ∀ j, 0 ≤ vacuumPaddedRatios r j := by
    intro j
    fin_cases j <;> simp [vacuumPaddedRatios, hr0]
  have hp1 : ∀ j, vacuumPaddedRatios r j < 1 := by
    intro j
    fin_cases j <;> simp [vacuumPaddedRatios, hr1]
  simpa only [vacuumPaddedRatios_entropy] using
    thermal_two_factor_small_weight_sum hn (vacuumPaddedRatios r) hp0 hp1 ht

/-- One thermal factor padded by vacuum satisfies the same d=2 large-weight bound. -/
theorem thermal_vacuum_padded_large_weight_sum {n : ℕ} (hn : 0 < n)
    {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : 0 < t) :
    (∑' k : Fin n × Fin 2 → ℕ,
      if Real.exp (-n * thermalEntropy r + 2 * Real.sqrt (n * t)) <
        thermalRawProductWeight (repeatedThermalRatios n (vacuumPaddedRatios r)) k
      then thermalRawProductWeight (repeatedThermalRatios n (vacuumPaddedRatios r)) k else 0) ≤
      Real.exp (-t) := by
  have hp0 : ∀ j, 0 ≤ vacuumPaddedRatios r j := by
    intro j
    fin_cases j <;> simp [vacuumPaddedRatios, hr0]
  have hp1 : ∀ j, vacuumPaddedRatios r j < 1 := by
    intro j
    fin_cases j <;> simp [vacuumPaddedRatios, hr1]
  simpa only [vacuumPaddedRatios_entropy] using
    thermal_two_factor_large_weight_sum hn (vacuumPaddedRatios r) hp0 hp1 ht

end CVQKD.Parallel.Probability
