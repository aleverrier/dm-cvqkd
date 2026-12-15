import CVQKD.VirtualSymmetry.MeasuredFiniteBra
import CVQKD.VirtualSymmetry.Compression
import CVQKD.Purification.FullCopyTensor
import CVQKD.Purification.PhysicalRecovery
import CVQKD.Heterodyne.Density
import CVQKD.TraceClass.TraceNormBlocks

/-! The actual ordinary optical measurement intertwines the fixed copy
compression and the constructed physical recovery channel. The untruncated
physical-to-Eve equivalence is used throughout; only the canonical state is
proved to lie in the finite copy image. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock
  CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The actual full optical bra of a finitely embedded physical vector is
the fixed cutoff inclusion of the literal contracted canonical-copy vector. -/
theorem eveBra_physicalEmbed_vec (n K : ℕ) (x : Space (ABModes n))
    (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    eveBra x (physicalEveEquiv n (physicalEmbed n K (vec C))) =
      cutoffInclude (ABModes n) K (contractedVector (fun a : ABIndex n K => x a.val) C) := by
  rw [physicalEmbed_eq_sum, map_sum, map_sum, cutoffInclude_eq_sum]
  simp only [map_smul, physicalPairKet, physicalEveEquiv_ket, eveBra_product,
    smul_smul,
    Fintype.sum_prod_type, vec_apply, contractedVector_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm, ← inner_conj_symm x (occupationKet a.val), occupationKet_inner_vector]

/-- Recovery is positive on the entire fixed canonical input, including the
complement of the attack-dependent Schmidt support. -/
theorem physicalRecovery_positive (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (X : TC (ABFinite n K)) (hX : X.val.IsPositive) :
    (physicalRecovery n K ρ e0 X).val.IsPositive := by
  have hM : (matrixEquiv.symm X).PosSemidef := by
    rw [← matrixEquiv_positive, LinearEquiv.apply_symm_apply]
    exact hX
  have hp := completelyPositive_positive _ (physicalRecovery_spec n K ρ hρ hs e0 he0).1 hM
  change (physicalRecovery n K ρ e0 (matrixEquiv (matrixEquiv.symm X))).val.IsPositive at hp
  rwa [LinearEquiv.apply_symm_apply] at hp

/-- The constructed physical recovery as a trace-norm continuous map on all
Hermitian operators of the fixed finite canonical-copy space. -/
def physicalRecoveryCLM (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1) :
    HermitianTC (ABFinite n K) →L[ℝ] HermitianTC (Blocks (Flag n K) E) :=
  positiveMapCLM (liftPositive (physicalRecovery n K ρ e0)
    (physicalRecovery_positive n K ρ hρ hs e0 he0))
    (fun _ h => liftPositive_positive _ _ h) zero_le_one (by
      intro T _
      change (trace (physicalRecovery n K ρ e0 (toTC T))).re ≤ 1 * (trace (toTC T)).re
      rw [(physicalRecovery_spec n K ρ hρ hs e0 he0).2.1, one_mul])

@[simp] theorem physicalRecoveryCLM_toTC (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (ABFinite n K)) :
    toTC (physicalRecoveryCLM n K ρ hρ hs e0 he0 T) = physicalRecovery n K ρ e0 (toTC T) := rfl

theorem physicalRecoveryCLM_positive (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    {T : HermitianTC (ABFinite n K)} (hT : Positive T) :
    Positive (physicalRecoveryCLM n K ρ hρ hs e0 he0 T) :=
  physicalRecovery_positive n K ρ hρ hs e0 he0 (toTC T) hT

theorem physicalRecoveryCLM_trace (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (ABFinite n K)) :
    realTrace (physicalRecoveryCLM n K ρ hρ hs e0 he0 T) = realTrace T := by
  change (trace (physicalRecovery n K ρ e0 (toTC T))).re = (trace (toTC T)).re
  rw [(physicalRecovery_spec n K ρ hρ hs e0 he0).2.1]

theorem physicalRecoveryCLM_classical (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (ABFinite n K)) :
    FlagDiagonal (toTC (physicalRecoveryCLM n K ρ hρ hs e0 he0 T)) :=
  (physicalRecovery_spec n K ρ hρ hs e0 he0).2.2.1 (toTC T)

theorem physicalRecoveryCLM_norm_le (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (ABFinite n K)) :
    ‖physicalRecoveryCLM n K ρ hρ hs e0 he0 T‖ ≤ ‖T‖ := by
  have h := positiveMap_norm_le (physicalRecoveryCLM n K ρ hρ hs e0 he0).toLinearMap
    (fun _ h => physicalRecoveryCLM_positive n K ρ hρ hs e0 he0 h) zero_le_one (by
      intro S _
      simp only [coe_coe, physicalRecoveryCLM_trace, one_mul, le_refl]) T
  simpa only [coe_coe, one_mul] using h

theorem physicalRecoveryCLM_norm_sub_le (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T S : HermitianTC (ABFinite n K)) :
    ‖physicalRecoveryCLM n K ρ hρ hs e0 he0 T - physicalRecoveryCLM n K ρ hρ hs e0 he0 S‖ ≤
      ‖T - S‖ := by
  rw [← map_sub]
  exact physicalRecoveryCLM_norm_le n K ρ hρ hs e0 he0 (T - S)

/-- Pointwise measured recovery on finite coordinates, with the actual channel
constructed from the flagged mixed extension. -/
theorem finiteBra_physicalRecovery (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (e0 : E) (he0 : ‖e0‖ = 1) (x : ABIndex n K → ℂ) :
    physicalRecovery n K ρ e0
      (rankOneTC (contractedVector x (canonicalMatrix (physicalTwirl n K (inputMarginal n K ρ))))
        (contractedVector x (canonicalMatrix (physicalTwirl n K (inputMarginal n K ρ))))) =
      crossMap (finiteBra x) (finiteBra x) (finiteFlagged n K (compressEve K ρ)) := by
  rw [← matrixEquiv_finiteContraction_vecRankOne]
  change ((physicalRecovery n K ρ e0).comp matrixEquiv.toLinearMap) _ = _
  rw [physicalRecovery_matrix, ← finiteBra_amplification]
  have hrec := (flaggedRecovery_spec n K (compressEve K ρ)
    (compressEve_positive K ρ hρ) e0 he0).2.2.2
  exact congrArg (crossMap (finiteBra x) (finiteBra x)) hrec

/-- The fixed compression exactly removes the already-proved canonical copy
inclusion after ordinary full optical measurement. -/
theorem photonCompression_measured_canonical (n K : ℕ) (x : Space (ABModes n))
    (M : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    photonCompression (ABModes n) K
      (crossMap (eveBra x) (eveBra x)
        (crossMap (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
          (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
          (rankOneTC (canonicalVector n K M) (canonicalVector n K M)))) =
      rankOneTC
        (contractedVector (fun a : ABIndex n K => x a.val) (canonicalMatrix (physicalTwirl n K M)))
        (contractedVector (fun a : ABIndex n K => x a.val) (canonicalMatrix (physicalTwirl n K M))) := by
  rw [crossMap_rankOne, crossMap_rankOne]
  change photonCompression (ABModes n) K
    (rankOneTC (eveBra x (physicalEveEquiv n (physicalEmbed n K (vec _))))
      (eveBra x (physicalEveEquiv n (physicalEmbed n K (vec _))))) = _
  rw [eveBra_physicalEmbed_vec]
  let y := contractedVector (fun a : ABIndex n K => x a.val)
    (canonicalMatrix (physicalTwirl n K M))
  have h := photonCompression_include (ABModes n) K (rankOneTC y y)
  rw [crossMap_rankOne] at h
  exact h

/-- Equality of the actual full retained bra outputs before the common
ordinary heterodyne density factor is applied. -/
theorem measured_physicalRecovery (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (x : Space (ABModes n)) :
    physicalRecovery n K ρ e0
      (photonCompression (ABModes n) K
        (crossMap (eveBra x) (eveBra x)
          (crossMap (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
            (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
            (rankOneTC (canonicalVector n K (inputMarginal n K ρ))
              (canonicalVector n K (inputMarginal n K ρ)))))) =
      crossMap (eveBra x) (eveBra x) (physicalFlagged n K ρ) := by
  rw [photonCompression_measured_canonical, finiteBra_physicalRecovery n K ρ hρ e0 he0,
    physicalFlagged_eq_include n K ρ hs, crossMap_eveBra_include]

/-- Exact pointwise intertwining for the accepted ordinary heterodyne field.
Acceptance remains subnormalized and both honest records are retained. -/
theorem acceptedDensity_physicalRecovery (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (A : Set (Outcome n × Outcome n)) (z : Outcome n × Outcome n) :
    physicalRecoveryCLM n K ρ hρ hs e0 he0
      (photonCompressionCLM (ABModes n) K
        (acceptedDensity n A (physicalToEve n
          (rankOneHermitian (canonicalVector n K (inputMarginal n K ρ)))) z)) =
      acceptedDensity n A (ofPositive (physicalFlagged n K ρ)
        (physicalFlagged_positive n K ρ hρ hs)) z := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, rawDensity, map_smul]
    congr 1
    apply operator_injective
    have h := measured_physicalRecovery n K ρ hρ hs e0 he0
      (opticalCoherent (recordAmplitude n z.1 z.2))
    exact congrArg (fun T => T.val) h
  · simp only [acceptedDensity, Set.indicator_of_notMem hz, map_zero]

end CVQKD.VirtualSymmetry
