import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact bounded continuous scalar filters of the approved clipping design.
Square identities are asserted on nonnegative spectral values. -/
noncomputable section
namespace CVQKD.Components

def lowerClipScalar (α x : ℝ) : ℝ := Real.sqrt (min 1 (x / α))
def upperClipScalar (β x : ℝ) : ℝ := Real.sqrt (β / max β x)
def clipDefectScalar (f : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (1 - (f x) ^ 2)

theorem continuous_lowerClipScalar (α : ℝ) : Continuous (lowerClipScalar α) := by
  unfold lowerClipScalar
  fun_prop

theorem continuous_upperClipScalar {β : ℝ} (hβ : 0 < β) :
    Continuous (upperClipScalar β) := by
  exact Real.continuous_sqrt.comp (continuous_const.div (continuous_const.max continuous_id)
    (fun x => ne_of_gt (lt_of_lt_of_le hβ (le_max_left β x))))

theorem continuous_clipDefectScalar {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (clipDefectScalar f) :=
  Real.continuous_sqrt.comp (continuous_const.sub (hf.pow 2))

theorem lowerClipScalar_sq {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (lowerClipScalar α x) ^ 2 = min 1 (x / α) :=
  Real.sq_sqrt (le_min zero_le_one (div_nonneg hx hα.le))

theorem upperClipScalar_sq {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    (upperClipScalar β x) ^ 2 = β / max β x :=
  Real.sq_sqrt (div_nonneg hβ.le (hβ.le.trans (le_max_left β x)))

theorem lowerClipScalar_sq_le_one {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (lowerClipScalar α x) ^ 2 ≤ 1 := by
  rw [lowerClipScalar_sq hα hx]
  exact min_le_left _ _

theorem upperClipScalar_sq_le_one {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    (upperClipScalar β x) ^ 2 ≤ 1 := by
  rw [upperClipScalar_sq hβ]
  exact (div_le_one (lt_of_lt_of_le hβ (le_max_left β x))).mpr (le_max_left β x)

theorem clipDefectScalar_sq {f : ℝ → ℝ} {x : ℝ} (hf : (f x) ^ 2 ≤ 1) :
    (clipDefectScalar f x) ^ 2 = 1 - (f x) ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr hf)

theorem lowerClipScalar_weighted_loss {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    x * (clipDefectScalar (lowerClipScalar α) x) ^ 2 = x * (1 - min 1 (x / α)) := by
  rw [clipDefectScalar_sq (lowerClipScalar_sq_le_one hα hx), lowerClipScalar_sq hα hx]

theorem upperClipScalar_weighted_loss {β x : ℝ} (hβ : 0 < β) :
    x * (clipDefectScalar (upperClipScalar β) x) ^ 2 = max (x - β) 0 := by
  rw [clipDefectScalar_sq (upperClipScalar_sq_le_one hβ x), upperClipScalar_sq hβ]
  by_cases hx : x ≤ β
  · rw [max_eq_left hx, div_self hβ.ne', sub_self, mul_zero, max_eq_right (sub_nonpos.mpr hx)]
  · have hbx : β ≤ x := le_of_not_ge hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hβ hbx)
    rw [max_eq_right hbx, max_eq_left (sub_nonneg.mpr hbx)]
    field_simp

@[simp] theorem lowerClipScalar_zero (α : ℝ) : lowerClipScalar α 0 = 0 := by
  simp [lowerClipScalar]

theorem upperClipScalar_eq_one {β x : ℝ} (hβ : 0 < β) (hx : x ≤ β) :
    upperClipScalar β x = 1 := by
  simp [upperClipScalar, max_eq_left hx, div_self hβ.ne']

theorem upperClipScalar_zero {β : ℝ} (hβ : 0 < β) : upperClipScalar β 0 = 1 :=
  upperClipScalar_eq_one hβ hβ.le

theorem lowerClipScalar_loss_at_threshold {α : ℝ} (hα : 0 < α) :
    α * (1 - min 1 (α / α)) = 0 := by simp [hα.ne']

theorem upperClipScalar_loss_at_threshold (β : ℝ) : max (β - β) 0 = 0 := by simp

end CVQKD.Components
