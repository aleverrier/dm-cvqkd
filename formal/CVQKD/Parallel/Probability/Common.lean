import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Scalar Chernoff estimates with the manuscript constants. No assertion about
quantum spectra or actual Gaussian component laws is made in this module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace CVQKD.Parallel.Probability

/-- Weighted Chernoff bound with a strict upper event. Zero weights contribute zero. -/
theorem weighted_upper_tail {Ω : Type*} (w X : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (a θ M : ℝ) (hθ : 0 ≤ θ)
    (hm : HasSum (fun x => w x * Real.exp (θ * X x)) M) :
    (∑' x, if a < X x then w x else 0) ≤ Real.exp (-θ * a) * M := by
  classical
  have hb (x : Ω) : (if a < X x then w x else 0) ≤
      Real.exp (-θ * a) * (w x * Real.exp (θ * X x)) := by
    split_ifs with hx
    · have he : 1 ≤ Real.exp (-θ * a + θ * X x) := by
        rw [Real.one_le_exp_iff]
        nlinarith
      have h := mul_le_mul_of_nonneg_left he (hw x)
      simpa only [Real.exp_add, mul_one, mul_assoc, mul_left_comm] using h
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw x) (Real.exp_pos _).le)
  have hnn (x : Ω) : 0 ≤ (if a < X x then w x else 0) := by split_ifs <;> simp_all
  have hs := hm.summable.mul_left (Real.exp (-θ * a))
  have ht := Summable.of_nonneg_of_le hnn hb hs
  exact (ht.tsum_le_tsum hb hs).trans_eq (hm.mul_left _).tsum_eq

/-- Weighted Chernoff bound with a strict lower event. -/
theorem weighted_lower_tail {Ω : Type*} (w X : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (a θ M : ℝ) (hθ : θ ≤ 0)
    (hm : HasSum (fun x => w x * Real.exp (θ * X x)) M) :
    (∑' x, if X x < a then w x else 0) ≤ Real.exp (-θ * a) * M := by
  have h := weighted_upper_tail w (fun x => -X x) hw (-a) (-θ) M
    (neg_nonneg.mpr hθ) (by simpa only [neg_mul_neg] using hm)
  simpa only [neg_lt_neg_iff, neg_neg, mul_neg, neg_mul] using h

/-- The positive Chernoff parameter has the exact subgamma exponent. -/
theorem subgamma_parameter {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    let s := Real.sqrt (2 * v * t)
    let θ := s / (v + s)
    0 ≤ θ ∧ θ < 1 ∧
      -θ * (s + t) + v * θ ^ 2 / (2 * (1 - θ)) = -t := by
  dsimp
  have hs : 0 < Real.sqrt (2 * v * t) := Real.sqrt_pos.mpr (by positivity)
  have hs2 := Real.sq_sqrt (show 0 ≤ 2 * v * t by positivity)
  have hd : 0 < v + Real.sqrt (2 * v * t) := by positivity
  refine ⟨by positivity, (div_lt_one hd).mpr (by linarith), ?_⟩
  have he : 1 - Real.sqrt (2 * v * t) / (v + Real.sqrt (2 * v * t)) =
      v / (v + Real.sqrt (2 * v * t)) := by field_simp; ring
  rw [he]
  field_simp
  nlinarith

/-- The negative Chernoff parameter has the exact quadratic exponent. -/
theorem subgaussian_parameter {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    let s := Real.sqrt (2 * v * t)
    let θ := -s / v
    θ ≤ 0 ∧ -θ * (-s) + v * θ ^ 2 / 2 = -t := by
  dsimp
  have hs2 := Real.sq_sqrt (show 0 ≤ 2 * v * t by positivity)
  refine ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hv.le, ?_⟩
  field_simp
  nlinarith

/-- A finite-measure upper tail from an explicitly supplied exponential-moment bound. -/
theorem subgamma_upper_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : Ω → ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hint : ∀ θ, 0 ≤ θ → θ < 1 → Integrable (fun x => Real.exp (θ * X x)) μ)
    (hmgf : ∀ θ, 0 ≤ θ → θ < 1 →
      mgf X μ θ ≤ Real.exp (v * θ ^ 2 / (2 * (1 - θ)))) :
    μ.real {x | Real.sqrt (2 * v * t) + t < X x} ≤ Real.exp (-t) := by
  let s := Real.sqrt (2 * v * t)
  let θ := s / (v + s)
  obtain ⟨hθ0, hθ1, he⟩ := subgamma_parameter hv ht
  change 0 ≤ θ at hθ0
  change θ < 1 at hθ1
  change -θ * (s + t) + v * θ ^ 2 / (2 * (1 - θ)) = -t at he
  calc
    _ ≤ μ.real {x | s + t ≤ X x} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      change s + t < X x at hx
      change s + t ≤ X x
      exact hx.le
    _ ≤ Real.exp (-θ * (s + t)) * mgf X μ θ :=
      measure_ge_le_exp_mul_mgf (s + t) hθ0 (hint θ hθ0 hθ1)
    _ ≤ Real.exp (-θ * (s + t)) * Real.exp (v * θ ^ 2 / (2 * (1 - θ))) := by
      gcongr; exact hmgf θ hθ0 hθ1
    _ = Real.exp (-t) := by rw [← Real.exp_add, he]

/-- A finite-measure lower tail from the negative-parameter quadratic MGF bound. -/
theorem subgaussian_lower_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : Ω → ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hint : ∀ θ, θ ≤ 0 → Integrable (fun x => Real.exp (θ * X x)) μ)
    (hmgf : ∀ θ, θ ≤ 0 → mgf X μ θ ≤ Real.exp (v * θ ^ 2 / 2)) :
    μ.real {x | X x < -Real.sqrt (2 * v * t)} ≤ Real.exp (-t) := by
  let s := Real.sqrt (2 * v * t)
  let θ := -s / v
  obtain ⟨hθ, he⟩ := subgaussian_parameter hv ht
  change θ ≤ 0 at hθ
  change -θ * (-s) + v * θ ^ 2 / 2 = -t at he
  calc
    _ ≤ μ.real {x | X x ≤ -s} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      change X x < -s at hx
      change X x ≤ -s
      exact hx.le
    _ ≤ Real.exp (-θ * (-s)) * mgf X μ θ :=
      measure_le_le_exp_mul_mgf (-s) hθ (hint θ hθ)
    _ ≤ Real.exp (-θ * (-s)) * Real.exp (v * θ ^ 2 / 2) := by
      gcongr; exact hmgf θ hθ
    _ = Real.exp (-t) := by rw [← Real.exp_add, he]

/-- Product-weight upper tail, with all exponential moment hypotheses explicit. -/
theorem weighted_subgamma_upper_tail {Ω : Type*} (w X : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (moment : ℝ → ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hsm : ∀ θ, 0 ≤ θ → θ < 1 → HasSum (fun x => w x * Real.exp (θ * X x)) (moment θ))
    (hbound : ∀ θ, 0 ≤ θ → θ < 1 → moment θ ≤ Real.exp (v * θ ^ 2 / (2 * (1 - θ)))) :
    (∑' x, if Real.sqrt (2 * v * t) + t < X x then w x else 0) ≤ Real.exp (-t) := by
  let s := Real.sqrt (2 * v * t)
  let θ := s / (v + s)
  obtain ⟨hθ0, hθ1, he⟩ := subgamma_parameter hv ht
  change 0 ≤ θ at hθ0
  change θ < 1 at hθ1
  change -θ * (s + t) + v * θ ^ 2 / (2 * (1 - θ)) = -t at he
  calc
    _ ≤ Real.exp (-θ * (s + t)) * moment θ :=
      weighted_upper_tail w X hw (s + t) θ (moment θ) hθ0 (hsm θ hθ0 hθ1)
    _ ≤ Real.exp (-θ * (s + t)) * Real.exp (v * θ ^ 2 / (2 * (1 - θ))) := by
      gcongr; exact hbound θ hθ0 hθ1
    _ = Real.exp (-t) := by rw [← Real.exp_add, he]

/-- Product-weight lower tail, with all exponential moment hypotheses explicit. -/
theorem weighted_subgaussian_lower_tail {Ω : Type*} (w X : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (moment : ℝ → ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hsm : ∀ θ, θ ≤ 0 → HasSum (fun x => w x * Real.exp (θ * X x)) (moment θ))
    (hbound : ∀ θ, θ ≤ 0 → moment θ ≤ Real.exp (v * θ ^ 2 / 2)) :
    (∑' x, if X x < -Real.sqrt (2 * v * t) then w x else 0) ≤ Real.exp (-t) := by
  let s := Real.sqrt (2 * v * t)
  let θ := -s / v
  obtain ⟨hθ, he⟩ := subgaussian_parameter hv ht
  change θ ≤ 0 at hθ
  change -θ * (-s) + v * θ ^ 2 / 2 = -t at he
  calc
    _ ≤ Real.exp (-θ * (-s)) * moment θ :=
      weighted_lower_tail w X hw (-s) θ (moment θ) hθ (hsm θ hθ)
    _ ≤ Real.exp (-θ * (-s)) * Real.exp (v * θ ^ 2 / 2) := by
      gcongr; exact hbound θ hθ
    _ = Real.exp (-t) := by rw [← Real.exp_add, he]


/-- Exact upper bound for the centered rate-one Gamma cumulant per copy. -/
theorem gamma_cumulant_upper {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    -z - Real.log (1 - z) ≤ z ^ 2 / (2 * (1 - z)) := by
  let g : ℝ → ℝ := fun x => x ^ 2 / (2 * (1 - x)) + x + Real.log (1 - x)
  have hd : ∀ x ∈ Set.Icc 0 z, HasDerivAt g (x ^ 2 / (2 * (1 - x) ^ 2)) x := by
    intro x hx
    have hne : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2] : 0 < 1 - x)
    have hlin := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    convert ((((hasDerivAt_id x).pow 2).div (hlin.const_mul 2) (by positivity)).add
      (hasDerivAt_id x)).add (hlin.log hne) using 1 <;> first | rfl | (dsimp; field_simp; ring)
  have hmono : MonotoneOn g (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      positivity
  have h := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  dsimp [g] at h
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, zero_div, zero_add,
    Real.log_one] at h
  linarith

/-- Exact lower bound used as the negative-parameter Gamma cumulant estimate. -/
theorem gamma_cumulant_lower {z : ℝ} (hz : z ≤ 0) :
    -z - Real.log (1 - z) ≤ z ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 + x + Real.log (1 - x)
  have hd : ∀ x ∈ Set.Icc z 0, HasDerivAt g (-x ^ 2 / (1 - x)) x := by
    intro x hx
    have hne : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2] : 0 < 1 - x)
    have hlin := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    convert ((((hasDerivAt_id x).pow 2).div_const 2).add (hasDerivAt_id x)).add
      (hlin.log hne) using 1 <;> first | rfl | (dsimp; field_simp; ring)
  have hmono : AntitoneOn g (Set.Icc z 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
        (by have := (interior_subset hx).2; linarith)
  have h := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  dsimp [g] at h
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, zero_div, zero_add,
    Real.log_one] at h
  linarith

end CVQKD.Parallel.Probability
