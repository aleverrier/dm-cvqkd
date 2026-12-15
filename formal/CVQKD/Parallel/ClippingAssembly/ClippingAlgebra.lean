import CVQKD.Parallel.ClippingAssembly.Assembly
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! Elementary algebra for the literal continuous-clipping expressions.
These lemmas introduce no canonical filter definitions and contain no
spectral expansions or thermal-loss calculations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Fixed-threshold scalar continuity; no spectral premise. -/
theorem clipping_f_continuous (α : ℝ) :
    Continuous (fun x : ℝ => Real.sqrt (min 1 (x / α))) := by fun_prop

theorem clipping_g_continuous {β : ℝ} (hβ : 0 < β) :
    Continuous (fun x : ℝ => Real.sqrt (β / max β x)) := by
  apply Continuous.sqrt
  exact continuous_const.div (continuous_const.max continuous_id)
    (fun x => ne_of_gt (lt_of_lt_of_le hβ (le_max_left β x)))

theorem clipping_h_continuous {α : ℝ} (hα : 0 < α) :
    Continuous (fun x : ℝ => 1 / Real.sqrt (max α x)) := by
  exact continuous_const.div ((continuous_const.max continuous_id).sqrt)
    (fun x => (Real.sqrt_pos.2 (lt_of_lt_of_le hα (le_max_left α x))).ne')

theorem clipping_reference_scalar {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (1 / Real.sqrt (max α x)) * x * (1 / Real.sqrt (max α x)) = min 1 (x / α) := by
  have hm : 0 < max α x := lt_of_lt_of_le hα (le_max_left _ _)
  have hs := Real.sq_sqrt hm.le
  have hz := (Real.sqrt_pos.2 hm).ne'
  by_cases hxa : x ≤ α
  · rw [max_eq_left hxa, min_eq_right ((div_le_one hα).mpr hxa)] at *
    field_simp
    nlinarith
  · have hax := le_of_not_ge hxa
    rw [max_eq_right hax, min_eq_left ((le_div_iff₀ hα).mpr (by simpa using hax))] at *
    field_simp
    nlinarith

theorem clipping_reference_scalar_bounds {α x : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ min 1 (x / α) ∧ min 1 (x / α) ≤ (1 / α) * x := by
  constructor
  · apply le_min hx1
    exact (le_div_iff₀ hα).mpr (by nlinarith)
  · simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using min_le_right (1 : ℝ) (x / α)

theorem clipping_conditional_scalar {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    Real.sqrt (β / max β x) * x * Real.sqrt (β / max β x) = min x β := by
  have hm : 0 < max β x := lt_of_lt_of_le hβ (le_max_left _ _)
  have hs := Real.sq_sqrt (div_nonneg hβ.le hm.le)
  by_cases hxb : x ≤ β
  · rw [max_eq_left hxb, div_self hβ.ne', Real.sqrt_one, min_eq_left hxb]
    ring
  · have hbx := le_of_not_ge hxb
    rw [max_eq_right hbx, min_eq_right hbx] at *
    have hxpos : 0 < x := lt_of_lt_of_le hβ hbx
    have he : (β / x) * x = β := div_mul_cancel₀ _ hxpos.ne'
    nlinarith

/-- The actual normalized-state operator lies in the fixed spectral band. -/
theorem normalized_operator_mem_Icc {T : HermitianTC H}
    (hp : Positive T) (ht : realTrace T = 1) :
    operator T ∈ Set.Icc (0 : H →L[ℂ] H) 1 := by
  have h0 := (nonneg_iff_isPositive _).mpr hp
  exact ⟨h0, (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mp (ht ▸ hp.operator_norm_le)⟩

theorem positiveContraction_spectrum {T : H →L[ℂ] H}
    (h0 : 0 ≤ T) (h1 : T ≤ 1) : spectrum ℝ T ⊆ Set.Icc 0 1 := by
  intro x hx
  exact ⟨spectrum_nonneg_of_nonneg h0 hx,
    (CFC.le_one_iff (R := ℝ) T (IsSelfAdjoint.of_nonneg h0)).mp h1 x hx⟩

/-- Literal F is a bounded positive contraction; it is not assigned a
trace-class type. -/
theorem clipping_F_contraction (α : ℝ) (T : H →L[ℂ] H) :
    0 ≤ cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) T ∧
      cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) T ≤ 1 := by
  constructor
  · exact cfc_nonneg (fun _ _ => Real.sqrt_nonneg _)
  · exact cfc_le_one _ T (fun x _ => Real.sqrt_le_one.mpr (min_le_left _ _))

/-- Literal G is a bounded positive contraction, for every beta>0. -/
theorem clipping_G_contraction {β : ℝ} (hβ : 0 < β) (T : H →L[ℂ] H) :
    0 ≤ cfc (fun x : ℝ => Real.sqrt (β / max β x)) T ∧
      cfc (fun x : ℝ => Real.sqrt (β / max β x)) T ≤ 1 := by
  constructor
  · exact cfc_nonneg (fun _ _ => Real.sqrt_nonneg _)
  · apply cfc_le_one
    intro x _
    apply Real.sqrt_le_one.mpr
    exact (div_le_one (lt_of_lt_of_le hβ (le_max_left _ _))).mpr (le_max_left _ _)

/-- Hermitian CFC sandwiches are a single scalar-functional-calculus
expression. This is algebra, not a spectral-to-loss expansion. -/
theorem sandwich_cfc_operator {T : HermitianTC H} (hp : Positive T)
    (f : ℝ → ℝ) (hf : Continuous f) :
    operator (sandwichMap (cfc f (operator T)) T) =
      cfc (fun x : ℝ => f x * x * f x) (operator T) := by
  have hs : IsSelfAdjoint (operator T) := IsSelfAdjoint.of_nonneg ((nonneg_iff_isPositive _).mpr hp)
  have hc : (cfc f (operator T)).adjoint = cfc f (operator T) := cfc_predicate f (operator T)
  change cfc f (operator T) * operator T * (cfc f (operator T)).adjoint = _
  rw [hc]
  rw [cfc_mul (fun x => f x * x) f (operator T) (hf.mul continuous_id).continuousOn hf.continuousOn,
    cfc_mul f (fun x : ℝ => x) (operator T) hf.continuousOn continuous_id.continuousOn,
    cfc_id' ℝ (operator T) hs]

/-- Literal trace-class J=h(rho) rho h(rho) has operator F squared. -/
theorem clipping_J_operator {α : ℝ} (hα : 0 < α) {T : HermitianTC H} (hp : Positive T) :
    operator (sandwichMap (cfc (fun x : ℝ => 1 / Real.sqrt (max α x)) (operator T)) T) =
      cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) (operator T) ^ 2 := by
  rw [sandwich_cfc_operator hp _ (clipping_h_continuous hα),
    ← cfc_pow _ 2 (operator T) (clipping_f_continuous α).continuousOn
      (IsSelfAdjoint.of_nonneg ((nonneg_iff_isPositive _).mpr hp))]
  apply cfc_congr
  intro x hx
  have hx0 := spectrum_nonneg_of_nonneg ((nonneg_iff_isPositive _).mpr hp) hx
  dsimp only
  rw [clipping_reference_scalar hα hx0, Real.sq_sqrt (le_min zero_le_one (div_nonneg hx0 hα.le))]

/-- Operator and trace bounds of the literal trace-class J. Alpha<=1 is
essential for the lower normalization bound. -/
theorem clipping_J_bounds {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {T : HermitianTC H} (hp : Positive T) (ht : realTrace T = 1) :
    let J := sandwichMap (cfc (fun x : ℝ => 1 / Real.sqrt (max α x)) (operator T)) T
    Positive J ∧ operator T ≤ operator J ∧ operator J ≤ (1 / α) • operator T ∧
      1 ≤ realTrace J ∧ realTrace J ≤ 1 / α := by
  let J := sandwichMap (cfc (fun x : ℝ => 1 / Real.sqrt (max α x)) (operator T)) T
  have hs : IsSelfAdjoint (operator T) := IsSelfAdjoint.of_nonneg ((nonneg_iff_isPositive _).mpr hp)
  have he : operator J = cfc (fun x : ℝ => min 1 (x / α)) (operator T) := by
    rw [sandwich_cfc_operator hp _ (clipping_h_continuous hα)]
    exact cfc_congr fun x hx => clipping_reference_scalar hα
      (spectrum_nonneg_of_nonneg ((nonneg_iff_isPositive _).mpr hp) hx)
  have hband := positiveContraction_spectrum (normalized_operator_mem_Icc hp ht).1
    (normalized_operator_mem_Icc hp ht).2
  have hlo : operator T ≤ operator J := by
    rw [he]
    nth_rw 1 [← cfc_id' ℝ (operator T) hs]
    exact cfc_mono (fun x hx =>
      (clipping_reference_scalar_bounds hα hα1 (hband hx).1 (hband hx).2).1)
      (by fun_prop) (by fun_prop)
  have hhi : operator J ≤ (1 / α) • operator T := by
    rw [he, ← cfc_const_mul_id (1 / α) (operator T) hs]
    exact cfc_mono (fun x hx =>
      (clipping_reference_scalar_bounds hα hα1 (hband hx).1 (hband hx).2).2)
      (by fun_prop) (by fun_prop)
  refine ⟨sandwichMap_positive _ hp, hlo, hhi, ?_, ?_⟩
  · simpa only [ht] using trace_mono hlo
  · have hhi' : operator J ≤ operator ((1 / α) • T) := by simpa only [map_smul] using hhi
    simpa only [map_smul, smul_eq_mul, ht, mul_one] using trace_mono hhi'

/-- Both conditional order caps, for the literal CFC filter on the
conditional state. No comparison with the unconditional state is asserted. -/
theorem clipping_G_caps {β : ℝ} (hβ : 0 < β) {T : HermitianTC H} (hp : Positive T) :
    let G := cfc (fun x : ℝ => Real.sqrt (β / max β x)) (operator T)
    operator (sandwichMap G T) ≤ operator T ∧
      operator (sandwichMap G T) ≤ β • (1 : H →L[ℂ] H) := by
  have hs : IsSelfAdjoint (operator T) := IsSelfAdjoint.of_nonneg ((nonneg_iff_isPositive _).mpr hp)
  have he : operator (sandwichMap (cfc (fun x : ℝ => Real.sqrt (β / max β x)) (operator T)) T) =
      cfc (fun x : ℝ => min x β) (operator T) := by
    rw [sandwich_cfc_operator hp _ (clipping_g_continuous hβ)]
    exact cfc_congr fun x hx => clipping_conditional_scalar hβ
      (spectrum_nonneg_of_nonneg ((nonneg_iff_isPositive _).mpr hp) hx)
  dsimp only
  rw [he]
  constructor
  · nth_rw 2 [← cfc_id' ℝ (operator T) hs]
    exact cfc_mono (fun x _ => min_le_left x β)
  · have h := cfc_le_algebraMap (fun x : ℝ => min x β) β (operator T)
      (fun x _ => min_le_right x β) (by fun_prop) hs
    simpa only [Algebra.algebraMap_eq_smul_one] using h

end CVQKD.Parallel.ClippingAssembly
