import CVQKD.Discrete.Assembly.Mixture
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

/-- Inversion outside the unit ball. An array of squared mass m is
scaled in amplitude by 1/max(1,m). This is a global comparison device. -/
def shrink (m : ℝ) : ℝ := (max 1 m)⁻¹

theorem shrink_range (x : ℝ) : 0 < shrink x ∧ shrink x ≤ 1 := by
  have hx : 1 ≤ max 1 x := le_max_left _ _
  exact ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one hx),inv_le_one_of_one_le₀ hx⟩

theorem shrink_id {x : ℝ} (hx : x ≤ 1) : shrink x = 1 := by
  rw [shrink,max_eq_left hx,inv_one]

theorem shrink_mul (x : ℝ) : shrink x * x = min 1 x := by
  rcases le_total x 1 with h|h
  · rw [shrink_id h,one_mul,min_eq_right h]
  · rw [shrink,max_eq_right h,inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one h).ne',min_eq_left h]

theorem shrink_mass (x : ℝ) : (shrink x)^2 * x ≤ 1 := by
  rw [pow_two,mul_assoc,shrink_mul]
  exact (mul_le_of_le_one_right (shrink_range x).1.le (min_le_left _ _)).trans (shrink_range x).2

theorem shrink_cost {x y d : ℝ} (hd : 0 ≤ d) :
    let a := shrink x
    let b := shrink y
    a*b*d + a*(a-b)*x + b*(b-a)*y ≤ d := by
  have hh (u v : ℝ) (hu : u ≤ v) :
      (shrink u - shrink v)*(shrink u*u - shrink v*v) ≤ 0 := by
    have h : shrink v ≤ shrink u := inv_anti₀ (by positivity : 0 < max 1 u) (max_le_max le_rfl hu)
    rw [shrink_mul,shrink_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (min_le_min le_rfl hu))
  have h : (shrink x - shrink y)*(shrink x*x - shrink y*y) ≤ 0 := by
    rcases le_total x y with h|h
    · exact hh _ _ h
    · rw [← neg_sub (shrink y) (shrink x),← neg_sub (shrink y*y) (shrink x*x),neg_mul_neg]
      exact hh _ _ h
  have ha := mul_le_one₀ (shrink_range x).2 (shrink_range y).1.le (shrink_range y).2
  dsimp only
  linarith [mul_le_of_le_one_left hd ha]

end CVQKD.Discrete
