import CVQKD.Components.FiniteCopySpectra
import CVQKD.Components.ClippingSpectralLosses

/-! Both loss identities for each literal finite-copy operator. The actual
spectral resolutions are proved inputs, not hypotheses of these endpoints. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem canonicalCopy_nontrivial (n : ℕ) : Nontrivial (CanonicalCopy n) := by
  refine ⟨⟨occupationKet (0 : Occupation (ABModes n)), 0, ?_⟩⟩
  intro hz
  have h := occupationKet_norm_sq (0 : Occupation (ABModes n))
  rw [hz] at h
  norm_num at h

theorem eveMarginal_clippingLosses (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    ClippingLossPair (eveMarginal n Λ) (finiteUnconditionalWeight n Λ) := by
  let := canonicalCopy_nontrivial n
  have h := eveMarginal_positive_spectralResolution n hn Λ hΛ
  dsimp only at h
  have hD := spectralDiscriminant_normSq Λ
  unfold quantumA quantumB at hD
  rw [hD] at h
  obtain ⟨_, _, _, _, e, hon, he, hs, _⟩ := h
  exact clippingLossPair_of_positive_spectralResolution (eveMarginal n Λ)
    (eveMarginal_positive n hn Λ hΛ) (eveMarginal_trace n hn Λ hΛ)
    (finiteUnconditionalWeight n Λ) (finiteUnconditionalWeight_nonneg n Λ hΛ) e hon he hs

theorem bobConditional_clippingLosses (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    ClippingLossPair (bobConditional n Λ y) (finiteConditionalWeight n Λ) := by
  let := canonicalCopy_nontrivial n
  have h := bobConditional_positive_spectralResolution n hn Λ hΛ y
  dsimp only at h
  rw [Complex.normSq_eq_norm_sq] at h
  obtain ⟨_, _, e, hon, he, hs, _⟩ := h
  exact clippingLossPair_of_positive_spectralResolution (bobConditional n Λ y)
    (bobConditional_positive n hn Λ hΛ y) (bobConditional_trace n hn Λ hΛ y)
    (finiteConditionalWeight n Λ) (finiteConditionalWeight_nonneg n Λ hΛ) e hon he hs

theorem actualFiniteCopy_clippingLosses :
    ∀ (n : ℕ), 0 < n → ∀ (Λ : ParameterMatrix),
      (1 - Λ * Λ.conjTranspose).PosDef → ∀ y : Outcome n,
      ClippingLossPair (eveMarginal n Λ) (finiteUnconditionalWeight n Λ) ∧
      ClippingLossPair (bobConditional n Λ y) (finiteConditionalWeight n Λ) := by
  intro n hn Λ hΛ y
  exact ⟨eveMarginal_clippingLosses n hn Λ hΛ, bobConditional_clippingLosses n hn Λ hΛ y⟩

end CVQKD.Components
