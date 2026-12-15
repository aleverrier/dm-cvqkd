import CVQKD.Discrete.Recovery.BranchForm

/-! The fixed photon compression and actual physical recovery. A finite
direct sum of Hilbert-space row norms represents the branch probabilities.
Branch outputs themselves are trace-class operators on the original Eve. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution InnerProductSpace

variable {H J E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def branchState (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (j : J) (z : H) : TC E :=
  block (Φ (rankOneTC z z)) j j

theorem branchState_positive (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive) (j : J) (z : H) :
    (branchState Φ j z).val.IsPositive :=
  (hp (rankOneTC z z) (isPositive_rankOne_self _)).conj_adjoint (coord j)

theorem branchState_sum (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (ht : ∀ T, trace (Φ T) = trace T) (z : H) :
    ∑ j, (trace (branchState Φ j z)).re = ‖z‖ ^ 2 := by
  unfold branchState
  rw [← Complex.re_sum, ← trace_eq_sum_block, ht, trace_rankOneTC]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm

theorem branch_roots (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, trace (Φ T) = trace T) :
    ∃ R : J → H →L[ℂ] H, (∀ j z, ‖R j z‖ ^ 2 = (trace (branchState Φ j z)).re) ∧
      (∀ z, ∑ j, ‖R j z‖ ^ 2 = ‖z‖ ^ 2) := by
  have hn (j : J) (z : H) : 0 ≤ (trace (branchState Φ j z)).re := by
    rw [trace_positive _ (branchState_positive Φ hp j z), Complex.ofReal_re]
    exact ENNReal.toReal_nonneg
  have ex (j : J) : ∃ R : H →L[ℂ] H, ∀ z, ‖R z‖ ^ 2 = (trace (branchState Φ j z)).re := by
    let φ := trace.comp ((crossMap (coord j) (coord j)).comp Φ)
    refine exists_branch_root φ (fun z => ?_) (hn j) (fun z => ?_)
    · change (trace (branchState Φ j z)).im = 0
      rw [trace_positive _ (branchState_positive Φ hp j z), Complex.ofReal_im]
    · exact (Finset.single_le_sum (f := fun k => (trace (branchState Φ k z)).re)
        (fun i _ => hn i z) (Finset.mem_univ j)).trans_eq (branchState_sum Φ ht z)
  choose R hR using ex
  exact ⟨R, hR, fun z => by simp_rw [hR]; exact branchState_sum Φ ht z⟩

abbrev Joint (n : ℕ) (H : Type*) [NormedAddCommGroup H] :=
  EveSpace (Occupation (ABModes n)) H

variable {n K : ℕ}

/-- The trace-preserving cutoff channel includes the vacuum fallback on
the complement. It is applied even to comparison vectors outside the cutoff. -/
def recoveryChannel (n K : ℕ) (ρ : TC (Joint n E)) (e₀ : E) :
    TC (CanonicalCopy n) →ₗ[ℂ] TC (Blocks (Flag n K) E) :=
  (physicalRecovery n K ρ e₀).comp (photonCompression (ABModes n) K)

theorem recoveryChannel_positive (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (T : TC (CanonicalCopy n)) (hT : T.val.IsPositive) :
    (recoveryChannel n K ρ e₀ T).val.IsPositive :=
  physicalRecovery_positive n K ρ hρ hs e₀ he₀ _ (photonCompression_positive _ _ T hT)

theorem recoveryChannel_trace (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (T : TC (CanonicalCopy n)) : trace (recoveryChannel n K ρ e₀ T) = trace T := by
  rw [recoveryChannel, LinearMap.comp_apply, (physicalRecovery_spec n K ρ hρ hs e₀ he₀).2.1,
    photonCompression_trace]

/-- Pull a tagged output through a general optical bra. This applies also
to discrete label kets, without any covariance property for the labels. -/
theorem tag_bra_block (i j : J) (x : Space (ABModes n)) (ρ : TC (Joint n E)) :
    block (crossMap (eveBra x) (eveBra x) (fullTag i ρ)) j j =
      if i = j then crossMap (eveBra x) (eveBra x) ρ else 0 := by
  have he : (coord (F := E) j).comp (flagInsertIsometry i).toContinuousLinearMap =
      if i = j then ContinuousLinearMap.id ℂ E else 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change TraceClass.insert i z j = _
    by_cases h : i = j
    · subst i
      simp
    · simp [h, Ne.symm h]
  rw [fullTag, crossMap_comp, eveBra_outputIsometry]
  delta block
  rw [crossMap_comp, ← comp_assoc, he]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    apply Subtype.ext
    simp [crossMap_val]

def canonicalInput (n K : ℕ) (ρ : TC (Joint n E)) : Joint n (CanonicalCopy n) :=
  physicalEveEquiv n (canonicalVector n K (inputMarginal n K ρ))

theorem undo_bra (U : ModeUnitary n) (x : Space (ABModes n)) (ρ : TC (Joint n E)) :
    crossMap (eveBra (abAction n U x)) (eveBra (abAction n U x))
      (crossMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap
        (eveABAction n U).toLinearIsometry.toContinuousLinearMap ρ) =
      crossMap (eveBra x) (eveBra x) ρ := by
  rw [crossMap_comp, eveBra_covariance (E := E) n U x]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- The state in each rotated recovery branch of the canonical input is
exactly its ensemble weight times the unrotated input's measured Eve state.
This equality is pointwise and precedes any acceptance test. -/
theorem canonical_branch (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (j : Flag n K) (x : Space (ABModes n)) :
    branchState (recoveryChannel n K ρ e₀) j
      (eveBra (abAction n ((fixedEnsemble n K).unitary j) x) (canonicalInput n K ρ)) =
      ((fixedEnsemble n K).weight j : ℂ) • crossMap (eveBra x) (eveBra x) ρ := by
  let y := abAction n ((fixedEnsemble n K).unitary j) x
  have he := measured_physicalRecovery n K ρ hρ hs e₀ he₀ y
  rw [crossMap_rankOne, crossMap_rankOne] at he
  change physicalRecovery n K ρ e₀ (photonCompression (ABModes n) K
    (rankOneTC (eveBra y (canonicalInput n K ρ)) (eveBra y (canonicalInput n K ρ)))) =
      crossMap (eveBra y) (eveBra y) (physicalFlagged n K ρ) at he
  unfold branchState recoveryChannel
  rw [LinearMap.comp_apply]
  rw [he, physicalFlagged, map_sum]
  delta block
  rw [map_sum]
  simp only [map_smul]
  change ∑ i, ((fixedEnsemble n K).weight i : ℂ) •
    block (crossMap (eveBra y) (eveBra y) (fullTag i _)) j j = _
  simp_rw [tag_bra_block]
  rw [Finset.sum_eq_single j]
  · unfold y
    rw [if_pos rfl, undo_bra _ x ρ]
  · intro i _ hi
    rw [if_neg hi, smul_zero]
  · simp

end CVQKD.Discrete
