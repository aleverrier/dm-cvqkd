import CVQKD.Components.ClippingFunctions
import CVQKD.TraceClass.ContinuousSpectralTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Actual bounded CFC filters and positive trace-class loss sandwiches.
Products in the operator identities live only in the bounded-operator algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Components
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def lowerClipFilter (α : ℝ) (ρ : HermitianTC H) : H →L[ℂ] H :=
  cfc (lowerClipScalar α) (operator ρ)

def upperClipFilter (β : ℝ) (ρ : HermitianTC H) : H →L[ℂ] H :=
  cfc (upperClipScalar β) (operator ρ)

def clippingLoss (f : ℝ → ℝ) (ρ : HermitianTC H) : HermitianTC H :=
  sandwichMap (cfc (clipDefectScalar f) (operator ρ)) ρ

theorem clippingLoss_positive (f : ℝ → ℝ) {ρ : HermitianTC H} (hρ : Positive ρ) :
    Positive (clippingLoss f ρ) := sandwichMap_positive _ hρ

theorem clippingLoss_operator (f : ℝ → ℝ) (hf : Continuous f)
    {ρ : HermitianTC H} (hρ : Positive ρ)
    (hb : ∀ x ∈ spectrum ℝ (operator ρ), (f x) ^ 2 ≤ 1) :
    operator (clippingLoss f ρ) = (1 - (cfc f (operator ρ)) ^ 2) * operator ρ := by
  let A := cfc (clipDefectScalar f) (operator ρ)
  have hA : IsSelfAdjoint A := IsSelfAdjoint.cfc
  have hA2 : A ^ 2 = 1 - (cfc f (operator ρ)) ^ 2 := by
    calc
      A ^ 2 = cfc (fun x => (clipDefectScalar f x) ^ 2) (operator ρ) :=
        (cfc_pow _ 2 _ (continuous_clipDefectScalar hf).continuousOn hρ.isSelfAdjoint).symm
      _ = cfc (fun x => 1 - (f x) ^ 2) (operator ρ) :=
        cfc_congr (fun x hx => clipDefectScalar_sq (hb x hx))
      _ = 1 - (cfc f (operator ρ)) ^ 2 := by
        rw [cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => (f x) ^ 2) (operator ρ)
          continuous_const.continuousOn (hf.pow 2).continuousOn,
          cfc_const_one (R := ℝ) (operator ρ) hρ.isSelfAdjoint,
          cfc_pow f 2 (operator ρ) hf.continuousOn hρ.isSelfAdjoint]
  have hc : Commute A (operator ρ) := (Commute.refl (operator ρ)).cfc_real _
  change A * (operator ρ * star A) = _
  rw [hA.star_eq, hc.eq.symm, ← mul_assoc, ← pow_two, hA2]

theorem positive_spectrum_nonneg {ρ : HermitianTC H} (hρ : Positive ρ)
    {x : ℝ} (hx : x ∈ spectrum ℝ (operator ρ)) : 0 ≤ x := by
  apply spectrum_nonneg_of_nonneg (a := operator ρ) _ hx
  exact (ContinuousLinearMap.nonneg_iff_isPositive (operator ρ)).mpr hρ

theorem lowerClippingLoss_operator {α : ℝ} (hα : 0 < α)
    {ρ : HermitianTC H} (hρ : Positive ρ) :
    operator (clippingLoss (lowerClipScalar α) ρ) =
      (1 - (lowerClipFilter α ρ) ^ 2) * operator ρ :=
  clippingLoss_operator _ (continuous_lowerClipScalar α) hρ
    (fun _ hx => lowerClipScalar_sq_le_one hα (positive_spectrum_nonneg hρ hx))

theorem upperClippingLoss_operator {β : ℝ} (hβ : 0 < β)
    {ρ : HermitianTC H} (hρ : Positive ρ) :
    operator (clippingLoss (upperClipScalar β) ρ) =
      (1 - (upperClipFilter β ρ) ^ 2) * operator ρ :=
  clippingLoss_operator _ (continuous_upperClipScalar hβ) hρ
    (fun x _ => upperClipScalar_sq_le_one hβ x)

theorem upperClipFilter_eq_one [Nontrivial H] {β : ℝ} (hβ : 0 < β) (hb : 1 ≤ β)
    {ρ : HermitianTC H} (hρ : Positive ρ) (ht : realTrace ρ = 1) :
    upperClipFilter β ρ = 1 := by
  unfold upperClipFilter
  rw [← cfc_const_one (R := ℝ) (operator ρ) hρ.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  apply upperClipScalar_eq_one hβ
  calc
    x ≤ ‖x‖ := le_abs_self x
    _ ≤ ‖operator ρ‖ := spectrum.norm_le_norm_of_mem hx
    _ ≤ realTrace ρ := hρ.operator_norm_le
    _ = 1 := ht
    _ ≤ β := hb

theorem upperClippingLoss_eq_zero [Nontrivial H] {β : ℝ} (hβ : 0 < β) (hb : 1 ≤ β)
    {ρ : HermitianTC H} (hρ : Positive ρ) (ht : realTrace ρ = 1) :
    clippingLoss (upperClipScalar β) ρ = 0 := by
  apply operator_injective
  rw [upperClippingLoss_operator hβ hρ, upperClipFilter_eq_one hβ hb hρ ht]
  simp

end CVQKD.Components
