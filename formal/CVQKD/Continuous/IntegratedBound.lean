import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace CVQKD.Continuous

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Nonnegative integrable local masses have square roots in `L²`, even when the
local masses exceed one and the underlying measure has infinite total mass. -/
theorem sqrt_memLp_two {m : Y → ℝ} (hm : Integrable m ν)
    (hm0 : 0 ≤ᵐ[ν] m) : MemLp (fun y => Real.sqrt (m y)) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun y => Real.sqrt (m y)) ν :=
    hm.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hmeas).2
  apply hm.congr
  filter_upwards [hm0] with y hy
  exact (Real.sq_sqrt hy).symm

/-- The integrated geometric mean is integrable and obeys Cauchy–Schwarz. -/
theorem integrated_sqrt_mul_le {m e : Y → ℝ}
    (hm : Integrable m ν) (he : Integrable e ν)
    (hm0 : 0 ≤ᵐ[ν] m) (he0 : 0 ≤ᵐ[ν] e) :
    Integrable (fun y => Real.sqrt (m y * e y)) ν ∧
      (∫ y, Real.sqrt (m y * e y) ∂ν) ≤
        Real.sqrt (∫ y, m y ∂ν) * Real.sqrt (∫ y, e y ∂ν) := by
  have hm2 := sqrt_memLp_two hm hm0
  have he2 := sqrt_memLp_two he he0
  have heq : (fun y => Real.sqrt (m y * e y)) =ᵐ[ν]
      (fun y => Real.sqrt (m y) * Real.sqrt (e y)) := by
    filter_upwards [hm0] with y hy
    exact Real.sqrt_mul hy (e y)
  constructor
  · exact (hm2.integrable_mul he2).congr heq.symm
  · rw [integral_congr_ae heq]
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall (fun y => Real.sqrt_nonneg (m y)))
      (Eventually.of_forall (fun y => Real.sqrt_nonneg (e y)))
      (by simpa using hm2) (by simpa using he2)
    have hmpow : (∫ y, Real.sqrt (m y) ^ (2 : ℝ) ∂ν) = ∫ y, m y ∂ν := by
      apply integral_congr_ae
      filter_upwards [hm0] with y hy
      rw [Real.rpow_two, Real.sq_sqrt hy]
    have hepow : (∫ y, Real.sqrt (e y) ^ (2 : ℝ) ∂ν) = ∫ y, e y ∂ν := by
      apply integral_congr_ae
      filter_upwards [he0] with y hy
      rw [Real.rpow_two, Real.sq_sqrt hy]
    simpa only [hmpow, hepow, ← Real.sqrt_eq_rpow] using hcs

/-- Integrating a pointwise filter disturbance retains the total mass of the
fiber, rather than replacing that mass by one. -/
theorem integrated_disturbance_mass_bound {m e f : Y → ℝ}
    (hm : Integrable m ν) (he : Integrable e ν)
    (hm0 : 0 ≤ᵐ[ν] m) (he0 : 0 ≤ᵐ[ν] e)
    (hfmeas : AEStronglyMeasurable f ν) (hf0 : 0 ≤ᵐ[ν] f)
    (hlocal : ∀ᵐ y ∂ν, f y ≤ 2 * Real.sqrt (m y * e y)) :
    Integrable f ν ∧ (∫ y, f y ∂ν) ≤
      2 * Real.sqrt ((∫ y, m y ∂ν) * (∫ y, e y ∂ν)) := by
  obtain ⟨hgint, hgcs⟩ := integrated_sqrt_mul_le hm he hm0 he0
  have hboundint : Integrable (fun y => 2 * Real.sqrt (m y * e y)) ν :=
    hgint.const_mul 2
  have hfint := hboundint.mono_nonneg hfmeas hf0 hlocal
  refine ⟨hfint, ?_⟩
  calc
    (∫ y, f y ∂ν) ≤ ∫ y, 2 * Real.sqrt (m y * e y) ∂ν :=
      integral_mono_ae hfint hboundint hlocal
    _ = 2 * ∫ y, Real.sqrt (m y * e y) ∂ν := integral_const_mul _ _
    _ ≤ 2 * (Real.sqrt (∫ y, m y ∂ν) * Real.sqrt (∫ y, e y ∂ν)) :=
      mul_le_mul_of_nonneg_left hgcs (by norm_num)
    _ = 2 * Real.sqrt ((∫ y, m y ∂ν) * (∫ y, e y ∂ν)) := by
      rw [Real.sqrt_mul (integral_nonneg_of_ae hm0)]

/-- Integrated filter disturbance with the actual local mass `m(y)` retained.
No pointwise trace bound, finite-measure or discretisation hypothesis is used.
Integrability of the disturbance is derived from the measurable domination. -/
theorem integrated_disturbance_bound {m e f : Y → ℝ} {c δ : ℝ}
    (hm : Integrable m ν) (he : Integrable e ν)
    (hm0 : 0 ≤ᵐ[ν] m) (he0 : 0 ≤ᵐ[ν] e)
    (hfmeas : AEStronglyMeasurable f ν) (hf0 : 0 ≤ᵐ[ν] f)
    (hlocal : ∀ᵐ y ∂ν, f y ≤ 2 * Real.sqrt (m y * e y))
    (hmass : (∫ y, m y ∂ν) ≤ 1) (herr : (∫ y, e y ∂ν) ≤ c * δ) :
    Integrable f ν ∧ (∫ y, f y ∂ν) ≤ 2 * Real.sqrt (c * δ) := by
  obtain ⟨hgint, hgcs⟩ := integrated_sqrt_mul_le hm he hm0 he0
  have hboundint : Integrable (fun y => 2 * Real.sqrt (m y * e y)) ν :=
    hgint.const_mul 2
  have hfint := hboundint.mono_nonneg hfmeas hf0 hlocal
  refine ⟨hfint, ?_⟩
  calc
    (∫ y, f y ∂ν) ≤ ∫ y, 2 * Real.sqrt (m y * e y) ∂ν :=
      integral_mono_ae hfint hboundint hlocal
    _ = 2 * ∫ y, Real.sqrt (m y * e y) ∂ν := integral_const_mul _ _
    _ ≤ 2 * (Real.sqrt (∫ y, m y ∂ν) * Real.sqrt (∫ y, e y ∂ν)) := by
      exact mul_le_mul_of_nonneg_left hgcs (by norm_num)
    _ ≤ 2 * (1 * Real.sqrt (c * δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (by simpa using Real.sqrt_le_sqrt hmass)
        (Real.sqrt_le_sqrt herr) (Real.sqrt_nonneg _) (by norm_num)
    _ = 2 * Real.sqrt (c * δ) := by ring

/-- The final product-measure bound from fiberwise disturbance.  The needed
integrability of the full error is proved by Fubini, not silently assumed.
The nonnegative fiber integrals retain their genuine local masses `m(y)`. -/
theorem product_disturbance_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] [SFinite ν]
    {m e : Y → ℝ} {f : X × Y → ℝ} {c δ : ℝ}
    (hm : Integrable m ν) (he : Integrable e ν)
    (hm0 : 0 ≤ᵐ[ν] m) (he0 : 0 ≤ᵐ[ν] e)
    (hfmeas : AEStronglyMeasurable f (μ.prod ν))
    (hf0 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 ≤ f (x, y))
    (hfslice : ∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ)
    (hlocal : ∀ᵐ y ∂ν, (∫ x, f (x, y) ∂μ) ≤ 2 * Real.sqrt (m y * e y))
    (hmass : (∫ y, m y ∂ν) ≤ 1) (herr : (∫ y, e y ∂ν) ≤ c * δ) :
    Integrable f (μ.prod ν) ∧ (∫ z, f z ∂μ.prod ν) ≤ 2 * Real.sqrt (c * δ) := by
  have hfibermeas : AEStronglyMeasurable (fun y => ∫ x, f (x, y) ∂μ) ν :=
    hfmeas.prod_swap.integral_prod_right'
  have hfiber0 : 0 ≤ᵐ[ν] (fun y => ∫ x, f (x, y) ∂μ) := by
    filter_upwards [hf0] with y hy
    exact integral_nonneg_of_ae hy
  obtain ⟨hfiberint, hfiberbound⟩ := integrated_disturbance_bound hm he hm0 he0
    hfibermeas hfiber0 hlocal hmass herr
  have hnormeq : (fun y => ∫ x, f (x, y) ∂μ) =ᵐ[ν]
      (fun y => ∫ x, ‖f (x, y)‖ ∂μ) := by
    filter_upwards [hf0] with y hy
    apply integral_congr_ae
    filter_upwards [hy] with x hx
    exact (Real.norm_of_nonneg hx).symm
  have hfint : Integrable f (μ.prod ν) :=
    (integrable_prod_iff' hfmeas).2 ⟨hfslice, hfiberint.congr hnormeq⟩
  refine ⟨hfint, ?_⟩
  rw [integral_prod_symm _ hfint]
  exact hfiberbound

end CVQKD.Continuous
