import CVQKD.Parallel.Reconciliation.Acceptance
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Actual inclusive rectangular acceptance, implemented by endpoint comparisons.
The equivalence to whole-box inclusion is proved, rather than replacing the
manuscript's test with a weaker point estimate. -/
noncomputable section
open MeasureTheory
open CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

/-- A fixed closed Gram rectangle. Nonemptiness is an explicit consistency field. -/
structure GramRectangle where
  lower : GramPoint
  upper : GramPoint
  consistent : lower ≤ upper

def GramRectangle.region (E : GramRectangle) : Set GramPoint := Set.Icc E.lower E.upper

/-- Literal lower endpoints of Alice's certified box. -/
def boxLower (n : ℕ) (X Yhat : Outcome n) (bLo D : ℝ) : GramPoint :=
  ![‖X‖ ^ 2 / n, bLo / n,
    (inner ℂ X Yhat).re / n - ‖X‖ * D / n,
    (inner ℂ X Yhat).im / n - ‖X‖ * D / n]

/-- Literal upper endpoints of Alice's certified box. -/
def boxUpper (n : ℕ) (X Yhat : Outcome n) (bHi D : ℝ) : GramPoint :=
  ![‖X‖ ^ 2 / n, bHi / n,
    (inner ℂ X Yhat).re / n + ‖X‖ * D / n,
    (inner ℂ X Yhat).im / n + ‖X‖ * D / n]

theorem certifiedBox_eq_Icc (n : ℕ) (X Yhat : Outcome n) (bLo bHi D : ℝ) :
    certifiedBox n X Yhat bLo bHi D =
      Set.Icc (boxLower n X Yhat bLo D) (boxUpper n X Yhat bHi D) := by
  ext e
  constructor
  · rintro ⟨hA, hB0, hB1, hR0, hR1, hI0, hI1⟩
    constructor <;> intro i <;> fin_cases i
    · simpa [boxLower] using hA.symm.le
    · exact hB0
    · exact hR0
    · exact hI0
    · simpa [boxUpper] using hA.le
    · exact hB1
    · exact hR1
    · exact hI1
  · rintro ⟨hl, hu⟩
    exact ⟨le_antisymm (hu 0) (hl 0), hl 1, hu 1, hl 2, hu 2, hl 3, hu 3⟩

theorem boxLower_le_boxUpper (n : ℕ) (X Yhat : Outcome n) {bLo bHi D : ℝ}
    (hB : bLo ≤ bHi) (hD : 0 ≤ D) :
    boxLower n X Yhat bLo D ≤ boxUpper n X Yhat bHi D := by
  have hζ : 0 ≤ ‖X‖ * D / (n : ℝ) := by positivity
  intro i
  fin_cases i
  · exact le_rfl
  · exact div_le_div_of_nonneg_right hB (Nat.cast_nonneg _)
  · change _ - _ ≤ _ + _
    linarith
  · change _ - _ ≤ _ + _
    linarith

/-- Exact endpoint comparisons, with inclusive boundaries. -/
def boxAccepted (E : GramRectangle) (n : ℕ) (X Yhat : Outcome n) (bLo bHi D : ℝ) : Prop :=
  E.lower ≤ boxLower n X Yhat bLo D ∧ boxUpper n X Yhat bHi D ≤ E.upper

/-- No loosening of the actual acceptance rule: the two formulations are equivalent. -/
theorem boxAccepted_iff_subset (E : GramRectangle) (n : ℕ) (X Yhat : Outcome n)
    {bLo bHi D : ℝ} (hB : bLo ≤ bHi) (hD : 0 ≤ D) :
    boxAccepted E n X Yhat bLo bHi D ↔
      certifiedBox n X Yhat bLo bHi D ⊆ E.region := by
  rw [certifiedBox_eq_Icc, GramRectangle.region,
    Set.Icc_subset_Icc_iff (boxLower_le_boxUpper n X Yhat hB hD)]
  rfl

theorem continuous_boxLower (n : ℕ) (Yhat : Outcome n) (bLo D : ℝ) :
    Continuous (fun X => boxLower n X Yhat bLo D) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [boxLower] <;> fun_prop

theorem continuous_boxUpper (n : ℕ) (Yhat : Outcome n) (bHi D : ℝ) :
    Continuous (fun X => boxUpper n X Yhat bHi D) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [boxUpper] <;> fun_prop

/-- Whole-box acceptance is measurable for the fixed literal reconstruction.
The only variable here is Alice's continuous record; announcements and target
are finite registers and can subsequently be combined by measurable cases. -/
theorem measurableSet_boxAccepted (E : GramRectangle) (n : ℕ)
    (Yhat : Outcome n) (bLo bHi D : ℝ) :
    MeasurableSet {X | boxAccepted E n X Yhat bLo bHi D} := by
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const (continuous_boxLower n Yhat bLo D).measurable
  · exact measurableSet_le (continuous_boxUpper n Yhat bHi D).measurable measurable_const

theorem continuous_empiricalGram (n : ℕ) :
    Continuous (fun p : Outcome n × Outcome n => empiricalGram n p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [empiricalGram] <;> fun_prop

theorem measurableSet_virtualGramEvent (n : ℕ) (E : GramRectangle) :
    MeasurableSet (virtualGramEvent n E.region) := by
  exact measurableSet_Icc.preimage (continuous_empiricalGram n).measurable

end CVQKD.Parallel.Reconciliation
