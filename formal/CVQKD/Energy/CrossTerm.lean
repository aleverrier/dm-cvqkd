import CVQKD.TraceClass.TraceNormSandwichContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A Hermitian cross-term estimate from positive real polarization. It uses
the established positive-decomposition trace norm, with no non-Hermitian norm
or purification assumption. The scalar optimization includes zero masses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory
namespace CVQKD.Energy
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The exact unhalved norm bound for a Hermitian order interval. -/
theorem norm_le_trace_of_positive_add_sub {D T : HermitianTC G}
    (hp : Positive (D + T)) (hm : Positive (D - T)) : ‖T‖ ≤ realTrace D := by
  have h := traceNorm_le_decomposition
    (hp.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (hm.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (by module : T = (1 / 2 : ℝ) • (D + T) - (1 / 2 : ℝ) • (D - T))
  change ‖T‖ ≤ _ at h
  simp only [map_smul, map_add, map_sub, smul_eq_mul] at h
  linarith

theorem sandwichMap_add_sub_sum (T : HermitianTC H) (A B : H →L[ℂ] G) :
    sandwichMap (A + B) T + sandwichMap (A - B) T =
      (2 : ℝ) • (sandwichMap A T + sandwichMap B T) := by
  apply operator_injective
  simp only [map_add, map_sub, map_smul, sandwichMap_operator, sandwich,
    add_comp, sub_comp, comp_add, comp_sub]
  module

theorem symmetricCross_eq_sandwich_sub (T : HermitianTC H) (A B : H →L[ℂ] G) :
    symmetricCross T A B = sandwichMap (A + B) T - sandwichMap A T - sandwichMap B T := by
  apply operator_injective
  simp only [symmetricCross_operator, map_sub, sandwichMap_operator, sandwich,
    map_add, add_comp, comp_add]
  abel

theorem sandwichMap_real_smul (T : HermitianTC H) (A : H →L[ℂ] G) (t : ℝ) :
    sandwichMap (t • A) T = (t * t) • sandwichMap A T := by
  apply operator_injective
  have ha : (t • A).adjoint = t • A.adjoint := by
    change ((t : ℂ) • A).adjoint = (t : ℂ) • A.adjoint
    rw [map_smulₛₗ]
    simp
  simp only [sandwichMap_operator, map_smul, sandwich, ha, smul_comp, comp_smul, smul_smul]

/-- A positive linear map can be applied before the polarization bound.
There is no trace-preservation or contraction hypothesis on this map. -/
theorem positiveMap_symmetricCross_norm_le (Φ : HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {T : HermitianTC H} (hT : Positive T) (A B : H →L[ℂ] H) :
    ‖Φ (symmetricCross T A B)‖ ≤
      realTrace (Φ (sandwichMap A T)) + realTrace (Φ (sandwichMap B T)) := by
  have hp := hΦ _ (sandwichMap_positive (A + B) hT)
  have hm := hΦ _ (sandwichMap_positive (A - B) hT)
  have h := traceNorm_le_decomposition
    (hp.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (hm.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (by simp only [symmetricCross, map_smul, map_sub, smul_sub] :
      Φ (symmetricCross T A B) =
        (1 / 2 : ℝ) • Φ (sandwichMap (A + B) T) -
          (1 / 2 : ℝ) • Φ (sandwichMap (A - B) T))
  have he := congrArg (fun S => realTrace (Φ S)) (sandwichMap_add_sub_sum T A B)
  simp only [map_add, map_smul, smul_eq_mul] at he h
  change ‖Φ (symmetricCross T A B)‖ ≤ _ at h
  linarith

/-- The adjustable bound used under the scalar integral. -/
theorem positiveMap_symmetricCross_norm_le_scaled
    (Φ : HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {T : HermitianTC H} (hT : Positive T) (A B : H →L[ℂ] H)
    {t : ℝ} (ht : 0 < t) :
    ‖Φ (symmetricCross T A B)‖ ≤
      t * realTrace (Φ (sandwichMap A T)) +
        t⁻¹ * realTrace (Φ (sandwichMap B T)) := by
  have h := positiveMap_symmetricCross_norm_le Φ hΦ hT (t • A) B
  have hc : symmetricCross T (t • A) B = t • symmetricCross T A B := by
    change symmetricCrossBilin T (t • A) B = t • symmetricCrossBilin T A B
    simp only [map_smul, LinearMap.smul_apply]
  rw [hc, map_smul, norm_smul, Real.norm_of_nonneg ht.le,
    sandwichMap_real_smul, map_smul, map_smul] at h
  simp only [smul_eq_mul] at h
  apply (mul_le_mul_iff_right₀ ht).mp
  simpa only [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] using h

/-- Scalar optimization without dividing by a possibly zero mass. The two
zero-mass cases use arbitrarily small positive comparison parameters. -/
theorem scalar_geometricMean_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → c ≤ t * a + t⁻¹ * b) :
    c ≤ 2 * Real.sqrt (a * b) := by
  by_cases ha0 : a = 0
  · have hc : c ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have hb1 : 0 < b + 1 := by linarith
      have hh := h ((b + 1) / ε) (div_pos hb1 hε)
      simp only [ha0, mul_zero, zero_add, inv_div] at hh
      have he : ε / (b + 1) * b ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hb1]
        nlinarith
      simpa only [zero_add] using hh.trans he
    simpa only [ha0, zero_mul, Real.sqrt_zero, mul_zero] using hc
  by_cases hb0 : b = 0
  · have hc : c ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have ha1 : 0 < a + 1 := by linarith
      have hh := h (ε / (a + 1)) (div_pos hε ha1)
      simp only [hb0, mul_zero, add_zero] at hh
      have he : ε / (a + 1) * a ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ha1]
        nlinarith
      simpa only [zero_add] using hh.trans he
    simpa only [hb0, mul_zero, Real.sqrt_zero] using hc
  have hap : 0 < Real.sqrt a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm ha0))
  have hbp : 0 < Real.sqrt b := Real.sqrt_pos.mpr (lt_of_le_of_ne hb (Ne.symm hb0))
  have hh := h (Real.sqrt b / Real.sqrt a) (div_pos hbp hap)
  have he : Real.sqrt b / Real.sqrt a * a +
      (Real.sqrt b / Real.sqrt a)⁻¹ * b = 2 * Real.sqrt (a * b) := by
    rw [Real.sqrt_mul ha, inv_div]
    have has := Real.sq_sqrt ha
    have hbs := Real.sq_sqrt hb
    field_simp
    nlinarith
  exact hh.trans_eq he

/-- Integrated Hermitian cross-term estimate for any positive measured
field. Its integrability premises are discharged by the actual optical map. -/
theorem integral_symmetricCross_norm_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Φ : X → HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ x T, Positive T → Positive (Φ x T))
    {T : HermitianTC H} (hT : Positive T) (A B : H →L[ℂ] H)
    (hiA : Integrable (fun x => realTrace (Φ x (sandwichMap A T))) μ)
    (hiB : Integrable (fun x => realTrace (Φ x (sandwichMap B T))) μ)
    (hiH : Integrable (fun x => ‖Φ x (symmetricCross T A B)‖) μ) :
    (∫ x, ‖Φ x (symmetricCross T A B)‖ ∂μ) ≤
      2 * Real.sqrt ((∫ x, realTrace (Φ x (sandwichMap A T)) ∂μ) *
        (∫ x, realTrace (Φ x (sandwichMap B T)) ∂μ)) := by
  apply scalar_geometricMean_bound
    (integral_nonneg (fun x => (hΦ x _ (sandwichMap_positive A hT)).trace_nonneg))
    (integral_nonneg (fun x => (hΦ x _ (sandwichMap_positive B hT)).trace_nonneg))
  intro t ht
  calc
    _ ≤ ∫ x, (t * realTrace (Φ x (sandwichMap A T)) +
        t⁻¹ * realTrace (Φ x (sandwichMap B T))) ∂μ :=
      integral_mono hiH ((hiA.const_mul t).add (hiB.const_mul t⁻¹))
        (fun x => positiveMap_symmetricCross_norm_le_scaled (Φ x) (hΦ x) hT A B ht)
    _ = _ := by rw [integral_add (hiA.const_mul t) (hiB.const_mul t⁻¹),
      integral_const_mul, integral_const_mul]

end CVQKD.Energy
