import CVQKD.Components.ClippingOperators

/-! Map the positive spectral trace-norm series to actual CFC loss traces,
then restore every zero-weight occupation index. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Components
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem lowerClippingLoss_hasSum (ρ : HermitianTC H) (hρ : Positive ρ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (e : {i : I // 0 < p i} → H) (hon : Orthonormal ℂ e)
    (he : ∀ i, operator ρ (e i) = (p i.val : ℂ) • e i)
    (hs : HasSum (fun i => p i.val • rankOneHermitian (e i)) ρ)
    {α : ℝ} (hα : 0 < α) :
    HasSum (fun i => p i * (1 - min 1 (p i / α)))
      (realTrace (clippingLoss (lowerClipScalar α) ρ)) := by
  have ht := spectral_sandwich_trace_hasSum ρ hρ (fun i : {i : I // 0 < p i} => p i.val)
    e hon he hs (clipDefectScalar (lowerClipScalar α))
    (continuous_clipDefectScalar (continuous_lowerClipScalar α))
  simp only [lowerClipScalar_weighted_loss hα (hp _)] at ht
  apply (hasSum_subtype_iff_of_support_subset (s := {i : I | 0 < p i})
    (f := fun i => p i * (1 - min 1 (p i / α))) ?_).mp ht
  intro i hi
  by_contra hn
  have hz : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
  exact hi (by simp [hz])

theorem upperClippingLoss_hasSum (ρ : HermitianTC H) (hρ : Positive ρ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (e : {i : I // 0 < p i} → H) (hon : Orthonormal ℂ e)
    (he : ∀ i, operator ρ (e i) = (p i.val : ℂ) • e i)
    (hs : HasSum (fun i => p i.val • rankOneHermitian (e i)) ρ)
    {β : ℝ} (hβ : 0 < β) :
    HasSum (fun i => max (p i - β) 0)
      (realTrace (clippingLoss (upperClipScalar β) ρ)) := by
  have ht := spectral_sandwich_trace_hasSum ρ hρ (fun i : {i : I // 0 < p i} => p i.val)
    e hon he hs (clipDefectScalar (upperClipScalar β))
    (continuous_clipDefectScalar (continuous_upperClipScalar hβ))
  simp only [upperClipScalar_weighted_loss hβ] at ht
  apply (hasSum_subtype_iff_of_support_subset (s := {i : I | 0 < p i})
    (f := fun i => max (p i - β) 0) ?_).mp ht
  intro i hi
  by_contra hn
  have hz : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
  exact hi (by simp [hz, max_eq_right (neg_nonpos.mpr hβ.le)])

def ClippingLossPair (ρ : HermitianTC H) (p : I → ℝ) : Prop :=
  ∀ (α : ℝ), 0 < α → ∀ (β : ℝ), 0 < β →
    let f := fun x : ℝ => Real.sqrt (min 1 (x / α))
    let g := fun x : ℝ => Real.sqrt (β / max β x)
    let F := cfc f (operator ρ)
    let G := cfc g (operator ρ)
    let LF := sandwichMap (cfc (fun x => Real.sqrt (1 - (f x) ^ 2)) (operator ρ)) ρ
    let LG := sandwichMap (cfc (fun x => Real.sqrt (1 - (g x) ^ 2)) (operator ρ)) ρ
    Positive LF ∧ Positive LG ∧
    operator LF = (1 - F ^ 2) * operator ρ ∧
    operator LG = (1 - G ^ 2) * operator ρ ∧
    HasSum (fun j => p j * (1 - min 1 (p j / α))) (realTrace LF) ∧
    HasSum (fun j => max (p j - β) 0) (realTrace LG) ∧
    realTrace LF = ∑' j, p j * (1 - min 1 (p j / α)) ∧
    realTrace LG = ∑' j, max (p j - β) 0 ∧
    (1 ≤ β → G = 1 ∧ LG = 0)

theorem clippingLossPair_of_positive_spectralResolution [Nontrivial H]
    (ρ : HermitianTC H) (hρ : Positive ρ) (htrace : realTrace ρ = 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (e : {i : I // 0 < p i} → H) (hon : Orthonormal ℂ e)
    (he : ∀ i, operator ρ (e i) = (p i.val : ℂ) • e i)
    (hs : HasSum (fun i => p i.val • rankOneHermitian (e i)) ρ) :
    ClippingLossPair ρ p := by
  intro α hα β hβ
  have hF := lowerClippingLoss_hasSum ρ hρ p hp e hon he hs hα
  have hG := upperClippingLoss_hasSum ρ hρ p hp e hon he hs hβ
  refine ⟨clippingLoss_positive _ hρ, clippingLoss_positive _ hρ,
    lowerClippingLoss_operator hα hρ, upperClippingLoss_operator hβ hρ,
    hF, hG, hF.tsum_eq.symm, hG.tsum_eq.symm, ?_⟩
  intro hb
  exact ⟨upperClipFilter_eq_one hβ hb hρ htrace, upperClippingLoss_eq_zero hβ hb hρ htrace⟩

end CVQKD.Components
