import CVQKD.Purification.PhysicalCovariance
import CVQKD.Invariant.Domination

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution CVQKD.Operator Matrix

/-- The actual unnormalised canonical purification in the existing physical
four-species Fock space. Its definition uses no spectral-rank or mass division. -/
def canonicalVector (n K : ℕ) (rho : Matrix (ABIndex n K) (ABIndex n K) ℂ) : PhysicalSpace n :=
  physicalEmbed n K (vec (canonicalMatrix (physicalTwirl n K rho)))

theorem physicalTwirl_posSemidef (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hrho : rho.PosSemidef) :
    (physicalTwirl n K rho).PosSemidef :=
  haarTwirl_positive _ _ (continuous_abCutoffRepresentation n K) hrho

theorem physicalTwirl_trace (n K : ℕ) (rho : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    (physicalTwirl n K rho).trace = rho.trace :=
  haarTwirl_trace _ _ (continuous_abCutoffRepresentation n K) rho

theorem physicalTwirl_invariant (n K : ℕ) (U : ModeUnitary n)
    (rho : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    (abCutoffRepresentation n K U).val * physicalTwirl n K rho *
      (abCutoffRepresentation n K U).valᴴ = physicalTwirl n K rho :=
  haarTwirl_invariant _ _ (continuous_abCutoffRepresentation n K) U rho

theorem canonicalVector_marginals (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hrho : rho.PosSemidef) :
    (vecRankOne (canonicalMatrix (physicalTwirl n K rho))).traceRight = physicalTwirl n K rho ∧
    (vecRankOne (canonicalMatrix (physicalTwirl n K rho))).traceLeft = (physicalTwirl n K rho)ᵀ :=
  canonical_marginals (physicalTwirl_posSemidef n K hrho)

theorem canonicalVector_norm_sq (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hrho : rho.PosSemidef) :
    ‖canonicalVector n K rho‖ ^ 2 = rho.trace.re := by
  rw [canonicalVector, LinearIsometry.norm_map,
    canonical_norm_sq (physicalTwirl_posSemidef n K hrho), physicalTwirl_trace]

theorem canonicalVector_norm_le_one (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hrho : rho.PosSemidef)
    (htrace : rho.trace.re ≤ 1) : ‖canonicalVector n K rho‖ ≤ 1 := by
  have h := canonicalVector_norm_sq n K hrho
  nlinarith [norm_nonneg (canonicalVector n K rho)]

theorem canonicalVector_fixed (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hrho : rho.PosSemidef) (U : ModeUnitary n) :
    passiveAction n U (canonicalVector n K rho) = canonicalVector n K rho := by
  rw [canonicalVector, physical_vec_covariance,
    canonicalMatrix_unitary_invariant (physicalTwirl_posSemidef n K hrho)
      (abCutoffRepresentation n K U) (physicalTwirl_invariant n K U rho)]

theorem canonicalVector_separate_supports (n K : ℕ)
    (rho : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    abPhotonCutoff n K (canonicalVector n K rho) = canonicalVector n K rho ∧
    copyPhotonCutoff n K (canonicalVector n K rho) = canonicalVector n K rho :=
  physicalEmbed_separate_supports n K _

theorem canonicalVector_total_support (n K : ℕ)
    (rho : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    physicalPhotonCutoff n (2 * K) (canonicalVector n K rho) = canonicalVector n K rho :=
  physicalEmbed_total_support n K _

/-- Direct application to the constructed physical vector. Every invariance,
support and norm premise of invariantVectorDomination is discharged here.
The reference remains the existing mixture of full normalized coherent vectors. -/
theorem canonicalGaussianDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {eta : ℝ}
    (heta0 : 0 < eta) (heta1 : eta < 1) (herr : errorBound n K eta < 1)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hrho : rho.PosSemidef)
    (htrace : rho.trace.re ≤ 1) :
    InnerProductSpace.rankOne ℂ (canonicalVector n K rho) (canonicalVector n K rho) ≤
      (normalizingMass n eta / (1 - errorBound n K eta)) • normalizedOperator n eta :=
  invariantVectorDomination n hn K heta0 heta1 herr _
    (canonicalVector_norm_le_one n K hrho htrace) (canonicalVector_fixed n K hrho)
    (canonicalVector_total_support n K rho)

end CVQKD.Purification
