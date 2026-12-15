import CVQKD.Discrete.Synthesis.Union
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

variable {K k q : ℕ} {η : ℝ}

theorem radial_exclusion (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (hq : 0 < q) (herr : errorBound n (K+q-1) η < 1)
    (A : ScoreTest n m l) (B : ScoreTest n m k) (hAB : ∀ r, A.accepted r ⊆ B.accepted r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : A.a ^ 2 ≤ A.h) (hb : B.a ^ 2 ≤ B.h)
    (L : Levels m →L[ℂ] Levels m) (hA : A.DiskBound s L) (hB : B.DiskBound t L)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : TraceClass.sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (htr : (TraceClass.trace ρ).re ≤ 1) (u v : ℝ) :
    let S := excluded n (scoreTilt A hs ha) (scoreTilt B ht hb) (A.exponent s) (B.exponent t) u v
    ∃ g : ArrayCoeff K q, RadialExpansion n η g (canonicalInput n K ρ) ∧
      (∫ Λ, radialAmplitude g Λ • radialVector n g Λ ∂truncatedMeasure n η) = canonicalInput n K ρ ∧
      retainedMass A L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
        (canonicalInput n K ρ - copyPiece n η g Sᶜ) ≤
        (q * (Real.exp (-u) + Real.exp (-v))) * ∫ Λ in S, radialEnergy g Λ ∂truncatedMeasure n η := by
  let S := excluded n (scoreTilt A hs ha) (scoreTilt B ht hb) (A.exponent s) (B.exponent t) u v
  have hS : MeasurableSet S := (OpticalTilt.measurable_bad _ _ _ _).union
    (OpticalTilt.measurable_bad _ _ _ _)
  obtain ⟨g,hg⟩ := canonical_radial hn h0 h1 hq herr (inputMarginal_positive n K ρ hρ)
    (by rw [inputMarginal_trace n K ρ hk]; exact htr)
  refine ⟨g,hg,?_,?_⟩
  · rw [← setIntegral_univ, (hg.integral (by omega) h1 _).2, hg.full]
    rfl
  · rw [canonicalInput,hg.subtract (by omega) h1 hS]
    exact hg.bad_union hq hn h1 A B hAB hs ht ha hb L hA hB ρ hρ hk e₀ he₀ u v

end CVQKD.Discrete
