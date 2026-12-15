import CVQKD.Purification.PhysicalRecoveryDefinitions
import CVQKD.Purification.PhysicalFlagProperties
import CVQKD.Purification.CanonicalMarginals
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.TraceClass CVQKD.Fock CVQKD.Resolution CVQKD.Invariant CVQKD.Operator Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem inputMarginal_positive (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hr : rho.val.IsPositive) : (inputMarginal n K rho).PosSemidef :=
  marginal_positive _ (compressEve_positive K rho hr)

theorem inputMarginal_trace (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    (inputMarginal n K rho).trace = trace rho := by
  rw [inputMarginal, marginal_trace, compressEve_trace K rho hs]

/-- On every simple supported operator tensor, this is literally id_AB tensor R.
Finite matrix units span all operators on the two physical cutoff supports. -/
theorem applyPhysicalRecovery_simple (n K : ℕ)
    (R : TC (ABFinite n K) →ₗ[ℂ] TC (Blocks (Flag n K) E))
    (A B : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    applyPhysicalRecovery n K R
      (includePhysicalMatrix n K (fun ab cd => A ab.1 cd.1 * B ab.2 cd.2)) =
      includeEve K (tensorTC A (R (matrixEquiv B))) := by
  rw [applyPhysicalRecovery, physicalCoordinates_include]
  congr 1
  apply block_ext
  intro l m
  rw [block_amplification, block_tensorTC]
  change R (matrixEquiv (A l m • B)) = A l m • R (matrixEquiv B)
  rw [map_smul, map_smul]

theorem physicalRecovery_matrix (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (e0 : E) :
    (physicalRecovery n K rho e0).comp matrixEquiv.toLinearMap =
      flaggedRecovery n K (compressEve K rho) e0 := by
  apply LinearMap.ext
  intro X
  change recoveryMatrixMap (finiteFlagged n K (compressEve K rho))
    (flagFallback (fallbackFlag n K) e0) (matrixEquiv.symm (matrixEquiv X)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The actual physical recovery channel: CP at every finite ancillary size,
TP and classical on every trace-class canonical input, and exact recovery of
the full physical flagged state. No finite-dimensional assumption on E. -/
theorem physicalRecovery_spec (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (hr : rho.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) (e0 : E) (he0 : ‖e0‖ = 1) :
    CompletelyPositive ((physicalRecovery n K rho e0).comp matrixEquiv.toLinearMap) ∧
    (∀ X : TC (ABFinite n K), trace (physicalRecovery n K rho e0 X) = trace X) ∧
    (∀ X, FlagDiagonal (physicalRecovery n K rho e0 X)) ∧
    applyPhysicalRecovery n K (physicalRecovery n K rho e0)
      (rankOneTC (canonicalVector n K (inputMarginal n K rho))
        (canonicalVector n K (inputMarginal n K rho))) = physicalFlagged n K rho := by
  have hc := compressEve_positive K rho hr
  obtain ⟨hcp,htp,hcl,hrec⟩ := flaggedRecovery_spec n K (compressEve K rho) hc e0 he0
  refine ⟨by rw [physicalRecovery_matrix]; exact hcp, ?_, ?_, ?_⟩
  · intro X
    exact recoveryMap_trace _ (finiteFlagged_positive n K _ hc) _ (flagFallback_trace _ _ he0) X
  · intro X
    exact hcl (matrixEquiv.symm X)
  · rw [applyPhysicalRecovery, physicalRecovery_matrix, canonicalPhysicalCoordinates]
    change includeEve K (amplification (flaggedRecovery n K (compressEve K rho) e0)
      (vecRankOne (canonicalMatrix (physicalTwirl n K (marginal (compressEve K rho)))))) = _
    rw [hrec, ← physicalFlagged_eq_include n K rho hs]

/-- A nonzero arbitrary complete Hilbert space supplies the normalized fallback.
This includes every nonzero separable Eve, and also nonseparable Eve. -/
theorem physicalRecovery_exists [Nontrivial E] (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (hr : rho.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    ∃ R : TC (ABFinite n K) →ₗ[ℂ] TC (Blocks (Flag n K) E),
      CompletelyPositive (R.comp matrixEquiv.toLinearMap) ∧
      (∀ X, trace (R X) = trace X) ∧ (∀ X, FlagDiagonal (R X)) ∧
      applyPhysicalRecovery n K R
        (rankOneTC (canonicalVector n K (inputMarginal n K rho))
          (canonicalVector n K (inputMarginal n K rho))) = physicalFlagged n K rho := by
  obtain ⟨e0,he0⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨physicalRecovery n K rho e0, physicalRecovery_spec n K rho hr hs e0 he0⟩

theorem inputCanonical_norm_sq (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (hr : rho.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    ‖canonicalVector n K (inputMarginal n K rho)‖ ^ 2 = (trace rho).re := by
  rw [canonicalVector_norm_sq n K (inputMarginal_positive n K rho hr), inputMarginal_trace n K rho hs]

/-- The requested direct Gaussian comparison for the actual canonical vector
constructed from an arbitrary physically supported, subnormalized attack. -/
theorem physicalCanonicalGaussianDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {eta : ℝ}
    (heta0 : 0 < eta) (heta1 : eta < 1) (herr : errorBound n K eta < 1)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (hr : rho.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) (ht : (trace rho).re ≤ 1) :
    InnerProductSpace.rankOne ℂ (canonicalVector n K (inputMarginal n K rho))
      (canonicalVector n K (inputMarginal n K rho)) ≤
      (normalizingMass n eta / (1 - errorBound n K eta)) • normalizedOperator n eta := by
  apply canonicalGaussianDomination n hn K heta0 heta1 herr (inputMarginal_positive n K rho hr)
  rwa [inputMarginal_trace n K rho hs]

end CVQKD.Purification
