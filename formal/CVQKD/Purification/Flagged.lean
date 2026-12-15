import CVQKD.Purification.FiniteEnsemble
import CVQKD.Purification.FlagClassical
import CVQKD.Purification.CanonicalVector
import CVQKD.TraceClass.ChannelExtension

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.TraceClass Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Exact finite flagged extension of the one fixed channel ensemble. E is
an arbitrary complete Hilbert space and the input may have infinite rank. -/
def finiteFlagged (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) :
    TC (Blocks (ABIndex n K) (Blocks (Flag n K) E)) :=
  ∑ j : Flag n K, ((fixedEnsemble n K).weight j : ℂ) •
    tag j (localCross (ensembleMatrix n K j) (ensembleMatrix n K j) rho)

/-- The finite Haar equality retains arbitrary trace-class side information. -/
theorem physicalTwirl_with_sideInformation (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) :
    channelExtension (physicalTwirl n K).toLinearMap rho =
      ∑ j : Flag n K, ((fixedEnsemble n K).weight j : ℂ) •
        localCross (ensembleMatrix n K j) (ensembleMatrix n K j) rho :=
  channelExtension_finite _ _ _ (fixedEnsemble_channel n K) rho

theorem finiteFlagged_marginal (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) :
    marginal (finiteFlagged n K rho) = physicalTwirl n K (marginal rho) := by
  simp only [finiteFlagged, map_sum, map_smul, marginal_tag, marginal_localCross]
  exact (fixedEnsemble_channel n K _).symm

theorem finiteFlagged_trace (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) :
    trace (finiteFlagged n K rho) = trace rho := by
  rw [← marginal_trace, finiteFlagged_marginal, physicalTwirl_trace, marginal_trace]

theorem finiteFlagged_positive (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E))
    (hr : rho.val.IsPositive) : (finiteFlagged n K rho).val.IsPositive := by
  have hj (j : Flag n K) :
      (((fixedEnsemble n K).weight j : ℂ) •
        (tag j (localCross (ensembleMatrix n K j) (ensembleMatrix n K j) rho)).val).IsPositive :=
    (tag_positive j _ (localCross_positive _ rho hr)).smul_of_nonneg
      (by exact_mod_cast (fixedEnsemble n K).weight_nonneg j)
  simp only [finiteFlagged, Submodule.coe_sum, Submodule.coe_smul]
  exact ContinuousLinearMap.isPositive_sum _ (fun j _ => hj j)

theorem finiteFlagged_classical (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) :
    OutputFlagDiagonal (finiteFlagged n K rho) := by
  exact outputFlagDiagonalSubmodule.sum_mem (fun j _ =>
    outputFlagDiagonalSubmodule.smul_mem _ (tag_flagDiagonal j _))

def flaggedRecovery (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) (e0 : E) :
    Matrix (ABIndex n K) (ABIndex n K) ℂ →ₗ[ℂ] TC (Blocks (Flag n K) E) :=
  recoveryMatrixMap (finiteFlagged n K rho) (flagFallback (fallbackFlag n K) e0)

/-- Complete flagged canonical recovery for arbitrary mixed trace-class E.
The output flag is classical for every source input, including off-support inputs. -/
theorem flaggedRecovery_spec (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E))
    (hr : rho.val.IsPositive) (e0 : E) (he0 : ‖e0‖ = 1) :
    CompletelyPositive (flaggedRecovery n K rho e0) ∧
    TracePreserving (flaggedRecovery n K rho e0) ∧
    (∀ X, FlagDiagonal (flaggedRecovery n K rho e0 X)) ∧
    amplification (flaggedRecovery n K rho e0)
      (vecRankOne (canonicalMatrix (physicalTwirl n K (marginal rho)))) = finiteFlagged n K rho := by
  have hs := finiteFlagged_positive n K rho hr
  refine ⟨recoveryMatrixMap_cp _ hs _ (flagFallback_positive _ _),
    recoveryMatrixMap_tp _ hs _ (flagFallback_trace _ _ he0), ?_, ?_⟩
  · intro X
    exact recovery_flagDiagonal _ (finiteFlagged_classical n K rho) _ (flagFallback_diagonal _ _) X
  · have h := recovery_canonical (finiteFlagged n K rho) hs (flagFallback (fallbackFlag n K) e0)
    rwa [finiteFlagged_marginal] at h

end CVQKD.Purification
