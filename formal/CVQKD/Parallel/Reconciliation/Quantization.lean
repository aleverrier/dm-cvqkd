import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Literal finite-precision scalar quantisers of v0.5, Section 8.
Radial clipping precedes the floor; coefficient floors are signed integer floors.
The range proofs concern every admissible scalar input, without an acceptance
assumption. Bounds with no radial clipping are stated separately. -/
noncomputable section
open MeasureTheory
namespace CVQKD.Parallel.Reconciliation

/-- The manuscript's two positive mesh widths, with `Δα = 1/J`, and a radial
clipping threshold that is an integer multiple of `Δr`. The energy threshold is
kept separate so that the announcement map is defined before any abort test. -/
structure Quantization where
  deltaR : ℝ
  deltaR_pos : 0 < deltaR
  radialLevels : ℕ
  J : ℕ
  J_pos : 0 < J

namespace Quantization

def deltaAlpha (q : Quantization) : ℝ := 1 / (q.J : ℝ)
def radiusMax (q : Quantization) : ℝ := (q.radialLevels : ℝ) * q.deltaR

def radialIndex (q : Quantization) (r : ℝ) : ℤ :=
  ⌊min r q.radiusMax / q.deltaR⌋

def radial (q : Quantization) (r : ℝ) : ℝ :=
  q.deltaR * (q.radialIndex r : ℝ)

def coefficientIndex (q : Quantization) (a : ℝ) : ℤ :=
  ⌊a / q.deltaAlpha⌋

def coefficient (q : Quantization) (a : ℝ) : ℝ :=
  q.deltaAlpha * (q.coefficientIndex a : ℝ)

theorem deltaAlpha_pos (q : Quantization) : 0 < q.deltaAlpha := by
  unfold deltaAlpha
  exact one_div_pos.mpr (by exact_mod_cast q.J_pos)

theorem radiusMax_nonneg (q : Quantization) : 0 ≤ q.radiusMax := by
  exact mul_nonneg (Nat.cast_nonneg _) q.deltaR_pos.le

theorem measurable_radialIndex (q : Quantization) : Measurable q.radialIndex := by
  exact Int.measurable_floor.comp ((measurable_id.min measurable_const).div_const _)

theorem measurable_radial (q : Quantization) : Measurable q.radial := by
  exact measurable_const.mul ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp q.measurable_radialIndex)

theorem measurable_coefficientIndex (q : Quantization) : Measurable q.coefficientIndex := by
  exact Int.measurable_floor.comp (measurable_id.div_const _)

theorem measurable_coefficient (q : Quantization) : Measurable q.coefficient := by
  exact measurable_const.mul ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp q.measurable_coefficientIndex)

theorem radialIndex_nonneg (q : Quantization) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ q.radialIndex r := by
  exact Int.floor_nonneg.mpr (div_nonneg (le_min hr q.radiusMax_nonneg) q.deltaR_pos.le)

theorem radialIndex_le (q : Quantization) (r : ℝ) :
    q.radialIndex r ≤ (q.radialLevels : ℤ) := by
  unfold radialIndex
  apply Int.floor_le_iff.mpr
  have h : min r q.radiusMax / q.deltaR ≤ (q.radialLevels : ℝ) := by
    rw [div_le_iff₀ q.deltaR_pos]
    exact min_le_right _ _
  push_cast
  linarith

/-- Exact finite radial alphabet, including its top endpoint. -/
theorem radialIndex_mem (q : Quantization) {r : ℝ} (hr : 0 ≤ r) :
    q.radialIndex r ∈ Finset.Icc 0 (q.radialLevels : ℤ) := by
  exact Finset.mem_Icc.mpr ⟨q.radialIndex_nonneg hr, q.radialIndex_le r⟩

theorem radial_nonneg (q : Quantization) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ q.radial r := by
  exact mul_nonneg q.deltaR_pos.le (by exact_mod_cast q.radialIndex_nonneg hr)

theorem radial_le_clipped (q : Quantization) (r : ℝ) :
    q.radial r ≤ min r q.radiusMax := by
  have h := (Int.floor_le (min r q.radiusMax / q.deltaR))
  have hh := (mul_le_mul_of_nonneg_left h q.deltaR_pos.le)
  change q.deltaR * (⌊min r q.radiusMax / q.deltaR⌋ : ℝ) ≤ min r q.radiusMax
  simpa only [mul_div_cancel₀ _ q.deltaR_pos.ne'] using hh

theorem radial_le (q : Quantization) (r : ℝ) : q.radial r ≤ r :=
  (q.radial_le_clipped r).trans (min_le_left _ _)

/-- The strict one-cell error applies to the clipped radius on all inputs. -/
theorem clipped_lt_radial_add (q : Quantization) (r : ℝ) :
    min r q.radiusMax < q.radial r + q.deltaR := by
  have h := Int.lt_floor_add_one (min r q.radiusMax / q.deltaR)
  have hh := mul_lt_mul_of_pos_left h q.deltaR_pos
  change min r q.radiusMax < q.deltaR * (⌊min r q.radiusMax / q.deltaR⌋ : ℝ) + q.deltaR
  simpa only [mul_div_cancel₀ _ q.deltaR_pos.ne', mul_add, mul_one] using hh

theorem radial_error (q : Quantization) {r : ℝ} (hr : r ≤ q.radiusMax) :
    0 ≤ r - q.radial r ∧ r - q.radial r < q.deltaR := by
  have h := q.clipped_lt_radial_add r
  rw [min_eq_left hr] at h
  exact ⟨sub_nonneg.mpr (q.radial_le r), by linarith⟩

theorem radial_zero (q : Quantization) : q.radial 0 = 0 := by
  simp [radial, radialIndex, min_eq_left q.radiusMax_nonneg]

theorem coefficient_le (q : Quantization) (a : ℝ) : q.coefficient a ≤ a := by
  have h := mul_le_mul_of_nonneg_left (Int.floor_le (a / q.deltaAlpha)) q.deltaAlpha_pos.le
  change q.deltaAlpha * (⌊a / q.deltaAlpha⌋ : ℝ) ≤ a
  simpa only [mul_div_cancel₀ _ q.deltaAlpha_pos.ne'] using h

theorem lt_coefficient_add (q : Quantization) (a : ℝ) :
    a < q.coefficient a + q.deltaAlpha := by
  have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (a / q.deltaAlpha)) q.deltaAlpha_pos
  change a < q.deltaAlpha * (⌊a / q.deltaAlpha⌋ : ℝ) + q.deltaAlpha
  simpa only [mul_div_cancel₀ _ q.deltaAlpha_pos.ne', mul_add, mul_one] using h

/-- Signed floors always round downward, including for negative coefficients. -/
theorem coefficient_error (q : Quantization) (a : ℝ) :
    0 ≤ a - q.coefficient a ∧ a - q.coefficient a < q.deltaAlpha := by
  exact ⟨sub_nonneg.mpr (q.coefficient_le a), by linarith [q.lt_coefficient_add a]⟩

theorem abs_coefficient_error (q : Quantization) (a : ℝ) :
    |a - q.coefficient a| < q.deltaAlpha := by
  rw [abs_of_nonneg (q.coefficient_error a).1]
  exact (q.coefficient_error a).2

theorem coefficientIndex_lower (q : Quantization) {a : ℝ} (ha : -1 ≤ a) :
    -(q.J : ℤ) ≤ q.coefficientIndex a := by
  apply Int.le_floor.mpr
  rw [le_div_iff₀ q.deltaAlpha_pos]
  simpa [deltaAlpha, ne_of_gt (show (0 : ℝ) < q.J by exact_mod_cast q.J_pos)] using ha

theorem coefficientIndex_upper (q : Quantization) {a : ℝ} (ha : a ≤ 1) :
    q.coefficientIndex a ≤ (q.J : ℤ) := by
  apply Int.floor_le_iff.mpr
  have h : a / q.deltaAlpha ≤ (q.J : ℝ) := by
    rw [div_le_iff₀ q.deltaAlpha_pos]
    simpa [deltaAlpha, ne_of_gt (show (0 : ℝ) < q.J by exact_mod_cast q.J_pos)] using ha
  push_cast
  linarith

/-- Both `-J` and `J` are retained: the signed alphabet has `2 J + 1` values. -/
theorem coefficientIndex_mem (q : Quantization) {a : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) :
    q.coefficientIndex a ∈ Finset.Icc (-(q.J : ℤ)) (q.J : ℤ) := by
  exact Finset.mem_Icc.mpr ⟨q.coefficientIndex_lower ha.1, q.coefficientIndex_upper ha.2⟩

theorem radial_norm_range_finite (q : Quantization) {V : Type*} [SeminormedAddCommGroup V] :
    (Set.range (fun y : V => q.radialIndex ‖y‖)).Finite := by
  apply (Finset.finite_toSet (Finset.Icc 0 (q.radialLevels : ℤ))).subset
  rintro _ ⟨y, rfl⟩
  exact q.radialIndex_mem (norm_nonneg y)

/-- The radius interval contains the true squared radius whenever no clipping occurs. -/
theorem radial_sq_interval (q : Quantization) {r : ℝ} (hr : 0 ≤ r)
    (hclip : r ≤ q.radiusMax) :
    (q.radial r) ^ 2 ≤ r ^ 2 ∧ r ^ 2 ≤ (q.radial r + q.deltaR) ^ 2 := by
  have hq := q.radial_nonneg hr
  have hle := q.radial_le r
  have herr := q.radial_error hclip
  constructor <;> nlinarith [q.deltaR_pos]

/-- The radial clipping endpoint is preserved exactly because it is on the mesh. -/
theorem radial_radiusMax (q : Quantization) : q.radial q.radiusMax = q.radiusMax := by
  simp only [radial, radialIndex, min_self, radiusMax]
  rw [mul_div_cancel_right₀ _ q.deltaR_pos.ne']
  simp
  ring

/-- Zero and both signed coefficient endpoints are kept exactly. -/
theorem coefficient_zero (q : Quantization) : q.coefficient 0 = 0 := by
  simp [coefficient, coefficientIndex]

theorem coefficient_one (q : Quantization) : q.coefficient 1 = 1 := by
  have hj : (q.J : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast q.J_pos)
  simp [coefficient, coefficientIndex, deltaAlpha, hj]

theorem coefficient_neg_one (q : Quantization) : q.coefficient (-1) = -1 := by
  have hj : (q.J : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast q.J_pos)
  have hf : ⌊-(q.J : ℝ)⌋ = -(q.J : ℤ) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using (Int.floor_intCast (R := ℝ) (-(q.J : ℤ)))
  simp [coefficient, coefficientIndex, deltaAlpha, hf, hj]

end Quantization
end CVQKD.Parallel.Reconciliation
