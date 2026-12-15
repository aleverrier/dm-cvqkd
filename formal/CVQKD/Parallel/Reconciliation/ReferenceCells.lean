import CVQKD.VirtualSymmetry.GaussianLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Gaussian finite announcement cells with their actual scalar integrals.
This module proves a general isometry-transport interface. Its announcements
are explicit input maps: the final protocol instantiation must supply the
literal block map and its almost-everywhere intertwining identity. No
independence under an arbitrary attack or after acceptance is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C]

/-- Literal Gaussian density retained in one deterministic announcement cell. -/
def gaussianCellDensity (n : ℕ) (announce : Outcome n → C) (s : ℝ) (c : C)
    (y : Outcome n) : ℝ :=
  if announce y = c then gaussianDensity n s y else 0

/-- The probability mass of the finite announcement cell, before any abort. -/
def gaussianCellMass (n : ℕ) (announce : Outcome n → C) (s : ℝ) (c : C) : ℝ :=
  ∫ y, gaussianCellDensity n announce s c y ∂volume

theorem measurable_gaussianCellDensity (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) (c : C) :
    Measurable (fun p : ℝ × Outcome n => gaussianCellDensity n announce p.1 c p.2) := by
  have hc : MeasurableSet {p : ℝ × Outcome n | announce p.2 = c} :=
    (measurableSet_singleton c).preimage (ha.comp measurable_snd)
  exact Measurable.ite hc (measurable_gaussianDensity n) measurable_const

theorem integrable_gaussianCellDensity (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : ℝ} (hs : 0 < s) (c : C) :
    Integrable (gaussianCellDensity n announce s c) volume := by
  have hc : MeasurableSet {y : Outcome n | announce y = c} :=
    (measurableSet_singleton c).preimage ha
  convert! (integrable_gaussianDensity n hs).indicator hc using 1

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem gaussianCellDensity_nonneg (n : ℕ) (announce : Outcome n → C)
    {s : ℝ} (hs : 0 < s) (c : C) (y : Outcome n) :
    0 ≤ gaussianCellDensity n announce s c y := by
  unfold gaussianCellDensity
  split_ifs
  · exact gaussianDensity_nonneg n hs y
  · exact le_rfl

set_option linter.unusedSectionVars false in
theorem gaussianCellDensity_le (n : ℕ) (announce : Outcome n → C)
    {s : ℝ} (hs : 0 < s) (c : C) (y : Outcome n) :
    gaussianCellDensity n announce s c y ≤ gaussianDensity n s y := by
  unfold gaussianCellDensity
  split_ifs
  · exact le_rfl
  · exact gaussianDensity_nonneg n hs y

theorem gaussianCellMass_nonneg (n : ℕ) (announce : Outcome n → C)
    {s : ℝ} (hs : 0 < s) (c : C) : 0 ≤ gaussianCellMass n announce s c :=
  integral_nonneg (gaussianCellDensity_nonneg n announce hs c)

theorem gaussianCellMass_le_one (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : ℝ} (hs : 0 < s) (c : C) :
    gaussianCellMass n announce s c ≤ 1 := by
  calc
    _ ≤ ∫ y, gaussianDensity n s y ∂volume :=
      integral_mono (integrable_gaussianCellDensity n ha hs c)
        (integrable_gaussianDensity n hs) (gaussianCellDensity_le n announce hs c)
    _ = 1 := integral_gaussianDensity n hs

/-- All cells, including zero-input defaults and clipped outputs, exhaust the law. -/
theorem sum_gaussianCellMass [Fintype C] (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : ℝ} (hs : 0 < s) :
    ∑ c, gaussianCellMass n announce s c = 1 := by
  unfold gaussianCellMass
  rw [← integral_finsetSum Finset.univ
    (fun c _ => integrable_gaussianCellDensity n ha hs c)]
  simpa only [gaussianCellDensity, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] using integral_gaussianDensity n hs

/-- Width measurability is global; normalization is separately proved for positive widths. -/
theorem measurable_gaussianCellMass (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) (c : C) :
    Measurable (fun s : ℝ => gaussianCellMass n announce s c) :=
  (measurable_gaussianCellDensity n ha c).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_gaussianCellMass_comp {L : Type*} [MeasurableSpace L]
    (n : ℕ) {announce : Outcome n → C} (ha : Measurable announce)
    {width : L → ℝ} (hw : Measurable width) (c : C) :
    Measurable (fun l => gaussianCellMass n announce (width l) c) :=
  (measurable_gaussianCellMass n ha c).comp hw

set_option linter.unusedSectionVars false in
/-- Cell masses can be transported through an almost-everywhere announcement identity.
This is the required form for the literal zero-radius default. -/
theorem gaussianCellMass_congr_ae (n : ℕ) {a b : Outcome n → C}
    (hab : a =ᵐ[volume] b) (s : ℝ) (c : C) :
    gaussianCellMass n a s c = gaussianCellMass n b s c := by
  apply integral_congr_ae
  filter_upwards [hab] with y hy
  simp only [gaussianCellDensity, hy]

/-- The existing literal Gaussian density is invariant under every REAL
orthogonal map, not merely complex-linear passive unitaries. -/
theorem gaussianDensity_realIsometry (n : ℕ)
    (e : Outcome n ≃ₗᵢ[ℝ] Outcome n) (s : ℝ) (y : Outcome n) :
    gaussianDensity n s (e y) = gaussianDensity n s y := by
  simp only [gaussianDensity, e.norm_map]

set_option linter.unusedSectionVars false in
/-- Change of variables for arbitrary measurable finite announcement cells.
The identity itself remains true without a measurability hypothesis because
both integrals use the same total Bochner convention. Applications also prove
cell integrability and normalization above. -/
theorem gaussianCellMass_comp_realIsometry (n : ℕ) (announce : Outcome n → C)
    (e : Outcome n ≃ₗᵢ[ℝ] Outcome n) (s : ℝ) (c : C) :
    gaussianCellMass n (announce ∘ e) s c = gaussianCellMass n announce s c := by
  have h := MeasureTheory.integral_comp e (gaussianCellDensity n announce s c)
  simpa only [gaussianCellMass, gaussianCellDensity, Function.comp_apply,
    gaussianDensity_realIsometry] using h

/-- Generic sphere-free law: the only map-specific premise is an explicit
almost-everywhere intertwining with a genuine real linear isometry. -/
theorem gaussianCellMass_of_ae_isometry (n : ℕ) {a canonical : Outcome n → C}
    (e : Outcome n ≃ₗᵢ[ℝ] Outcome n)
    (ha : a =ᵐ[volume] canonical ∘ e) (s : ℝ) (c : C) :
    gaussianCellMass n a s c = gaussianCellMass n canonical s c := by
  rw [gaussianCellMass_congr_ae n ha]
  exact gaussianCellMass_comp_realIsometry n canonical e s c

/-- A nonzero block projection has a null zero locus in the ordinary real
Lebesgue measure of the record space. This also handles simultaneous finitely
many zero-block exceptions through `ae_all_iff`. -/
theorem linearMap_ne_zero_ae (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Outcome n →ₗ[ℝ] V) (hf : f ≠ 0) :
    ∀ᵐ y : Outcome n ∂volume, f y ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  have hk : f.ker ≠ ⊤ := by
    intro h
    exact hf (LinearMap.ker_eq_top.mp h)
  change (volume : Measure (Outcome n)) (f.ker : Set (Outcome n)) = 0
  exact Measure.addHaar_submodule (volume : Measure (Outcome n)) f.ker hk

/-- The same zero-locus exception has exactly zero mass under the literal
Gaussian density. The Lebesgue-null proof justifies every positive width. -/
theorem gaussian_linearMap_zero_mass (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Outcome n →ₗ[ℝ] V) (hf : f ≠ 0) (s : ℝ) :
    (∫ y : Outcome n, if f y = 0 then gaussianDensity n s y else 0 ∂volume) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [linearMap_ne_zero_ae n f hf] with y hy
  simp [hy]

section UniformTarget
variable {Z : Type*} [Fintype Z]

/-- Actual pair-cell mass after a fresh independent uniform finite target. -/
def uniformTargetCellMass (n : ℕ) (announce : Z → Outcome n → C)
    (s : ℝ) (z : Z) (c : C) : ℝ :=
  (Fintype.card Z : ℝ)⁻¹ * gaussianCellMass n (announce z) s c

/-- Finite product-law form of the reference interface, with no sphere measure
or independence premise about an attack. Instantiating the actual channel
requires the actual block isometries and the displayed a.e. identity. -/
theorem uniformTargetCellMass_eq (n : ℕ) (announce : Z → Outcome n → C)
    (canonical : Outcome n → C) (e : Z → Outcome n ≃ₗᵢ[ℝ] Outcome n)
    (htransport : ∀ z, announce z =ᵐ[volume] canonical ∘ e z)
    (s : ℝ) (z : Z) (c : C) :
    uniformTargetCellMass n announce s z c =
      (Fintype.card Z : ℝ)⁻¹ * gaussianCellMass n canonical s c := by
  unfold uniformTargetCellMass
  rw [gaussianCellMass_of_ae_isometry n (e z) (htransport z)]

end UniformTarget
end CVQKD.Parallel.Reconciliation
