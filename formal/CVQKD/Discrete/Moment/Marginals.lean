import CVQKD.Discrete.Moment.Spectra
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

variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
include hΛ hn
/-- Averaged disturbance with the actual two finite-copy spectra. No
basis or support assumptions on either optical density are required. -/
theorem marginal_bound {K : Type*} (d : HilbertBasis K ℂ (Space (Fin n))) {R : ℝ}
    (hR : 0 < R) {f g : ℝ → ℝ} (h : ResidualBound f g) :
    filterCost hn hΛ hR d ≤
      weightedSpectrum (finiteUnconditionalWeight n Λ) (fun p => f (R*p)) +
      weightedSpectrum (finiteConditionalWeight n Λ) g := by
  let p := finiteUnconditionalWeight n Λ
  let q := finiteConditionalWeight n Λ
  obtain ⟨u,ho,he,ht,_⟩ :=
    positive_spectralResolution_of_columnGram p
      (finiteUnconditionalColumn n Λ) (eveMarginal n Λ) (finiteUnconditionalWeight_nonneg n Λ hΛ)
      (fun j k => by by_cases hjk : j = k <;> simpa only [hjk, if_true, if_false] using
        finiteUnconditionalColumn_gram n Λ hΛ j k)
      (finiteUnconditionalColumn_hasSum n hn Λ hΛ)
  rw [weightedSpectrum_positive p,weightedSpectrum_positive q]
  refine spectral_majorant hΛ hn d hR h
    (fun i : {i // 0 < p i} => p i.val) (fun i => i.property) u ho he ht
    (fun j : {j // 0 < q j} => q j.val) (fun j => j.property) ?_
  intro y
  obtain ⟨e,ho',he',ht',_⟩ :=
    positive_spectralResolution_of_columnGram q (finiteConditionalColumn n Λ y)
      (bobConditional n Λ y) (finiteConditionalWeight_nonneg n Λ hΛ)
      (fun j k => by by_cases hjk : j = k <;> simpa only [hjk, if_true, if_false] using
        finiteConditionalColumn_gram n Λ hΛ y j k)
      (finiteConditionalColumn_hasSum n hn Λ hΛ y)
  exact ⟨e,ho',he',ht'⟩

end CVQKD.Discrete
