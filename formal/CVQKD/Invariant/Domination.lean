import CVQKD.Invariant.Identification
import CVQKD.Invariant.RankBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution CVQKD.Operator

theorem fixedSpace_closed (n : ℕ) : IsClosed (fixedSpace n : Set (PhysicalSpace n)) := by
  have h : (fixedSpace n : Set (PhysicalSpace n)) =
      ⋂ U : ModeUnitary n, {x | passiveAction n U x = x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, mem_fixedSpace]
  rw [h]
  exact isClosed_iInter (fun U => isClosed_eq (passiveAction n U).continuous continuous_id)

theorem physicalPhotonCutoffSpace_closed (n Q : ℕ) :
    IsClosed (physicalPhotonCutoffSpace n Q : Set (PhysicalSpace n)) := by
  change IsClosed {x | physicalPhotonCutoff n Q x - x = 0}
  exact isClosed_eq ((physicalPhotonCutoff n Q).continuous.sub continuous_id) continuous_const

theorem invariantCutoff_closed (n Q : ℕ) : IsClosed (invariantCutoff n Q : Set (PhysicalSpace n)) :=
  (fixedSpace_closed n).inter (physicalPhotonCutoffSpace_closed n Q)

instance invariantCutoff_completeSpace (n Q : ℕ) : CompleteSpace (invariantCutoff n Q) :=
  (invariantCutoff_closed n Q).completeSpace_coe

/-- Orthogonal projector defined from actual fixed vectors and actual photon support. -/
def invariantCutoffProjection (n Q : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  (invariantCutoff n Q).starProjection

theorem invariantCutoffProjection_eq_pairCutoffProjection (n : ℕ) (hn : 2 ≤ n) (K : ℕ) :
    invariantCutoffProjection n (2 * K) = pairCutoffProjection n K := by
  unfold invariantCutoffProjection pairCutoffProjection
  congr 1
  exact invariantCutoff_eq_pairCutoff n hn K

theorem invariantGaussianDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    invariantCutoffProjection n (2 * K) ≤
      (normalizingMass n η / (1 - errorBound n K η)) • normalizedOperator n η := by
  rw [invariantCutoffProjection_eq_pairCutoffProjection n (by omega) K]
  exact (normalizedGaussianDomination n hn K hη0 hη1 herr).2.2.2.2.2.1

/-- A subnormalized vector supported in a closed subspace has rank one bounded
by its orthogonal projector. The vector is not renormalized. -/
theorem rankOne_le_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (ψ : H) (hψ : ψ ∈ V) (hnorm : ‖ψ‖ ≤ 1) :
    InnerProductSpace.rankOne ℂ ψ ψ ≤ V.starProjection := by
  apply (ContinuousLinearMap.le_def _ _).mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨V.starProjection_isSymmetric.isSelfAdjoint.sub
    (InnerProductSpace.isPositive_rankOne_self ψ).isSelfAdjoint, ?_⟩
  intro h
  have hi : inner ℂ ψ h = inner ℂ ψ (V.starProjection h) := by
    have hi := V.inner_starProjection_left_eq_right ψ h
    rwa [V.starProjection_eq_self_iff.mpr hψ] at hi
  have hbound : ‖inner ℂ ψ h‖ ≤ ‖V.starProjection h‖ := by
    rw [hi]
    exact (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (V.starProjection h)])
  have hp : (inner ℂ (V.starProjection h) h).re = ‖V.starProjection h‖ ^ 2 :=
    V.re_inner_starProjection_eq_normSq h
  have hr : (inner ℂ (InnerProductSpace.rankOne ℂ ψ ψ h) h).re = ‖inner ℂ ψ h‖ ^ 2 := by
    simp only [InnerProductSpace.rankOne_apply, inner_smul_left]
    rw [Complex.conj_mul']
    norm_cast
  change 0 ≤ (inner ℂ (V.starProjection h - InnerProductSpace.rankOne ℂ ψ ψ h) h).re
  rw [inner_sub_left, Complex.sub_re, hp, hr]
  nlinarith [norm_nonneg (inner ℂ ψ h), norm_nonneg (V.starProjection h)]

/-- Direct invariant-vector corollary. Its only support premise is the physical
photon cutoff; membership in the pair span is proved by the invariant theorem. -/
theorem invariantVectorDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (Ψ : PhysicalSpace n) (hΨ : ‖Ψ‖ ≤ 1)
    (hfixed : ∀ U : ModeUnitary n, passiveAction n U Ψ = Ψ)
    (hcut : physicalPhotonCutoff n (2 * K) Ψ = Ψ) :
    InnerProductSpace.rankOne ℂ Ψ Ψ ≤
      (normalizingMass n η / (1 - errorBound n K η)) • normalizedOperator n η := by
  exact (rankOne_le_starProjection (pairCutoff n K) Ψ
    (fixed_vector_mem_pairCutoff n (by omega) K Ψ hfixed hcut) hΨ).trans
    (normalizedGaussianDomination n hn K hη0 hη1 herr).2.2.2.2.2.1

end CVQKD.Invariant
