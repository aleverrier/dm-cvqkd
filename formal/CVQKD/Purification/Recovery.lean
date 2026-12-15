import CVQKD.Purification.SupportInverse
import CVQKD.TraceClass.Support
import CVQKD.TraceClass.Tensor
import CVQKD.TraceClass.MatrixInterface

/-! Canonical-purification recovery for arbitrary positive mixed trace-class
extensions. Only the source register is finite dimensional. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open Matrix CVQKD.TraceClass
variable {I F : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The input-first Choi operator, including a normalized fallback on the
complement of the Schmidt support. No state trace or flag weight is divided by. -/
def recoveryChoi (sigma : TC (Blocks I F)) (zeta : TC F) : TC (Blocks I F) :=
  let C := canonicalMatrix (marginal sigma)
  localCross (supportInverse C) (supportInverse C) sigma + tensorTC (1 - spectralSupport C) zeta

def recoveryMatrixMap (sigma : TC (Blocks I F)) (zeta : TC F) : Matrix I I ℂ →ₗ[ℂ] TC F :=
  choiMap (recoveryChoi sigma zeta)

/-- The same channel on the entire concrete source trace-class space. -/
def recoveryMap (sigma : TC (Blocks I F)) (zeta : TC F) :
    TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC F :=
  (recoveryMatrixMap sigma zeta).comp matrixEquiv.symm.toLinearMap

theorem recoveryChoi_positive (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (hz : zeta.val.IsPositive) : (recoveryChoi sigma zeta).val.IsPositive := by
  have hr := marginal_positive sigma hs
  have hC : (canonicalMatrix (marginal sigma)).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  exact (localCross_positive _ sigma hs).add
    (tensorTC_positive _ (complementSupport_positive hC) zeta hz)

theorem recoveryChoi_marginal (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (htz : trace zeta = 1) : marginal (recoveryChoi sigma zeta) = 1 := by
  have hr := marginal_positive sigma hs
  obtain ⟨hC, hD, hP, hPpos, hQpos, hPP, hCD, hDC, hPr, hDrD, hCQ⟩ := canonical_support_inverse hr
  simp only [recoveryChoi, map_add, marginal_localCross, marginal_tensorTC]
  rw [hD.eq, hDrD, htz, one_smul]
  abel

theorem recoveryMatrixMap_cp (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (hz : zeta.val.IsPositive) : CompletelyPositive (recoveryMatrixMap sigma zeta) :=
  choiMap_completelyPositive _ (recoveryChoi_positive sigma hs zeta hz)

theorem recoveryMatrixMap_tp (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (htz : trace zeta = 1) : TracePreserving (recoveryMatrixMap sigma zeta) :=
  choiMap_tracePreserving _ (recoveryChoi_marginal sigma hs zeta htz)

theorem recoveryMap_trace (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (htz : trace zeta = 1) (X : TC (EuclideanSpace ℂ I)) :
    trace (recoveryMap sigma zeta X) = trace X := by
  change trace (recoveryMatrixMap sigma zeta (matrixEquiv.symm X)) = _
  rw [recoveryMatrixMap_tp sigma hs zeta htz]
  have h := matrixEquiv_trace (matrixEquiv.symm X)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Exact recovery of the entire mixed extension from the literal canonical
purification. Subnormalization and singular/zero marginals require no cases. -/
theorem recovery_canonical (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) :
    amplification (recoveryMatrixMap sigma zeta)
      (vecRankOne (canonicalMatrix (marginal sigma))) = sigma := by
  have hr := marginal_positive sigma hs
  obtain ⟨hC, hD, hP, hPpos, hQpos, hPP, hCD, hDC, hPr, hDrD, hCQ⟩ := canonical_support_inverse hr
  change amplification (choiMap (recoveryChoi sigma zeta))
    (fun ab cd => canonicalMatrix (marginal sigma) ab.1 ab.2 *
      starRingEnd ℂ (canonicalMatrix (marginal sigma) cd.1 cd.2)) = sigma
  rw [amplification_choi_vector]
  simp only [recoveryChoi, map_add]
  rw [localCross_comp, hCD, extension_support sigma hs _ hP hPr,
    localCross_tensorTC, hCQ, zero_mul, tensorTC_zero, add_zero]

/-- The unrestricted-output canonical extension theorem. Its conclusions
contain neither hidden channel-existence premises nor a finite-rank-Eve witness. -/
theorem canonical_extension (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (hz : zeta.val.IsPositive) (htz : trace zeta = 1) :
    CompletelyPositive (recoveryMatrixMap sigma zeta) ∧
    TracePreserving (recoveryMatrixMap sigma zeta) ∧
    (∀ X : TC (EuclideanSpace ℂ I), trace (recoveryMap sigma zeta X) = trace X) ∧
    amplification (recoveryMatrixMap sigma zeta)
      (vecRankOne (canonicalMatrix (marginal sigma))) = sigma :=
  ⟨recoveryMatrixMap_cp sigma hs zeta hz, recoveryMatrixMap_tp sigma hs zeta htz,
    recoveryMap_trace sigma hs zeta htz, recovery_canonical sigma hs zeta⟩

end CVQKD.Purification
