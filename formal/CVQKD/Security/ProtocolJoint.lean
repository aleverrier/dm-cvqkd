import CVQKD.Security.ClassicalRefinement
import CVQKD.Security.PublicKeys
import CVQKD.Parallel.Reconciliation.PrehashCorrectness

/-! The actual decoded raw string is retained before hashing. Every marginal
and mismatch identity is derived from the existing accepted/bad kernels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation.ReconciliationProtocol
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol n m r q V)

/-- A missing actual decoder output has zero accepted weight. -/
theorem acceptedKernel_guess_none (i : RawTargets n × P.PublicTranscript) (xy : Records n)
    (hnone : P.guess i.1 xy = none) : P.acceptedKernel.weight i xy = 0 := by
  simp only [acceptedKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  apply Finset.sum_eq_zero
  intro a _
  apply if_neg
  rintro ⟨ha,ho⟩
  have hz : a.1 = i.1 := congrArg Prod.fst ho
  rcases ha with ⟨_,zhat,hguess,_,_⟩
  rw [hz, hnone] at hguess
  cases hguess

/-- Retain Alice's actual successful Option-valued guess next to Bob's target
and the original public transcript. No default guess is manufactured. -/
def decodedKernel : FiniteClassicalKernel (Records n)
    (RawTargets n × (RawTargets n × P.PublicTranscript)) :=
  P.acceptedKernel.refineSome (fun i => P.guess i.1) (fun i => P.measurable_guess i.1)

theorem decodedKernel_marginal_weight (i : RawTargets n × P.PublicTranscript)
    (xy : Records n) : (∑ a, P.decodedKernel.weight (a,i) xy) = P.acceptedKernel.weight i xy :=
  P.acceptedKernel.refineSome_marginal_weight (fun i => P.guess i.1)
    (fun i => P.measurable_guess i.1) P.acceptedKernel_guess_none i xy

/-- The previously proved incorrect-acceptance kernel is literally the mask
for a wrong actual Option-valued guess on the accepted kernel. -/
theorem badKernel_eq_guess_mask (i : RawTargets n × P.PublicTranscript) (xy : Records n) :
    P.badKernel.weight i xy =
      if P.guess i.1 xy = some i.1 then 0 else P.acceptedKernel.weight i xy := by
  simp only [badKernel, acceptedKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  by_cases hg : P.guess i.1 xy = some i.1
  · simp only [hg, ite_true]
    apply Finset.sum_eq_zero
    intro a _
    apply if_neg
    rintro ⟨⟨_,hbad⟩,ho⟩
    have hz : a.1 = i.1 := congrArg Prod.fst ho
    exact hbad (by simpa only [hz] using hg)
  · simp only [hg, ite_false]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ho : P.output a.1 a.2 xy = i
    · have hz : a.1 = i.1 := congrArg Prod.fst ho
      have hga : P.guess a.1 xy ≠ some a.1 := by simpa only [hz] using hg
      simp [ho, hga]
    · simp [ho]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- Raw Alice/Bob strings with all original finite public messages retained
as orthogonal Hilbert blocks alongside the arbitrary Eve system. -/
def decodedBlocks (w : Records n → HermitianTC E) :
    RawTargets n × RawTargets n → HermitianTC (CVQKD.TraceClass.Blocks P.PublicTranscript E) :=
  fun ab => diagonalAssembly (fun Q => P.decodedKernel.mapDensity w (recordMeasure n) (ab.1,(ab.2,Q)))

theorem decodedBlocks_positive {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n))
    (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (ab : RawTargets n × RawTargets n) :
    Positive (P.decodedBlocks w ab) :=
  diagonalAssembly_positive _ (fun Q => P.decodedKernel.mapDensity_positive hi hp (ab.1,(ab.2,Q)))

/-- Exact operator marginal, derived from actual kernel integration. -/
theorem decodedBlocks_bobMarginal {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    bobMarginal (P.decodedBlocks w) = fun z =>
      diagonalAssembly (fun Q => P.acceptedKernel.mapDensity w (recordMeasure n) (z,Q)) := by
  funext z
  have hs : diagonalAssembly (fun Q => ∑ a,
      P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,Q))) =
      ∑ a, diagonalAssembly (fun Q => P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,Q))) := by
    have he : (fun Q => ∑ a, P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,Q))) =
        ∑ a, fun Q => P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,Q)) := by
      funext Q
      simp only [Finset.sum_apply]
    rw [he]
    simpa only [diagonalAssemblyCLM_apply] using
      (map_sum (diagonalAssemblyCLM (J := P.PublicTranscript) (E := E))
        (fun a Q => P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,Q))) Finset.univ)
  change (∑ a, diagonalAssembly (fun Q => P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,Q)))) = _
  rw [← hs]
  congr 1
  funext Q
  exact P.acceptedKernel.refineSome_marginal (fun i => P.guess i.1)
    (fun i => P.measurable_guess i.1) P.acceptedKernel_guess_none hi hp (z,Q)

/-- Actual decoded unequal-string probability is exactly the old bad-kernel mass. -/
theorem decodedBlocks_mismatchMass {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    mismatchMass (P.decodedBlocks w) =
      ∑ i, realTrace (P.badKernel.mapDensity w (recordMeasure n) i) := by
  let c (i : RawTargets n × (RawTargets n × P.PublicTranscript)) : ℝ :=
    if i.1 = i.2.1 then 0 else 1
  have hm : mismatchMass (P.decodedBlocks w) =
      ∑ i, c i * realTrace (P.decodedKernel.mapDensity w (recordMeasure n) i) := by
    simp only [mismatchMass, decodedBlocks, diagonalAssembly_trace, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro z _
    by_cases haz : a = z <;> simp [c, haz]
  have hw (xy : Records n) : (∑ i, c i * P.decodedKernel.weight i xy) =
      ∑ i, P.badKernel.weight i xy := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, ite_mul, zero_mul, one_mul]
    change (∑ a, if a = i.1 then 0 else
      (P.acceptedKernel.refineSome (fun i => P.guess i.1)
        (fun i => P.measurable_guess i.1)).weight (a,i) xy) = _
    have hsplit := FiniteClassicalKernel.refineSome_unequal_weight P.acceptedKernel
      (fun i => P.guess i.1) (fun i => P.measurable_guess i.1)
      P.acceptedKernel_guess_none (fun i => i.1) i xy
    simpa only [FiniteClassicalKernel.refineSome] using
      hsplit.trans (P.badKernel_eq_guess_mask i xy).symm
  rw [hm, FiniteClassicalKernel.weighted_mapDensity_trace _ c hi hp,
    FiniteClassicalKernel.mapDensity_trace_eq _ hi hp]
  simp only [hw]

variable {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

/-- Marginalising the actual final Alice key gives the exact current accepted
Bob-key/public-seed state, including the full pre-hashing transcript and Eve. -/
theorem actual_joint_bob_marginal (p : F → ℝ) (hash : F → RawTargets n → K)
    {w : Records n → HermitianTC E} (hi : Integrable w (recordMeasure n))
    (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    bobPublicMarginal (publicJointState p hash (P.decodedBlocks w)) =
      publicSeedState p hash (fun z => diagonalAssembly (fun Q =>
        P.acceptedKernel.mapDensity w (recordMeasure n) (z,Q))) := by
  rw [publicJoint_bob_marginal, P.decodedBlocks_bobMarginal hi hp]

/-- Actual accepted final-key mismatch mass, averaged over its actual public
PA seed. This closes the full probabilistic interface from raw correctness. -/
theorem actual_final_mismatch_mass_le (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    publicMismatchMass p hash (P.decodedBlocks w) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  have h := publicMismatchMass_le p hp hash (P.decodedBlocks w) (P.decodedBlocks_positive hi hwp)
  rw [P.decodedBlocks_mismatchMass hi hwp] at h
  exact h.trans (P.actual_incorrectAccepted_mass_le hi hwp hm)

end CVQKD.Parallel.Reconciliation.ReconciliationProtocol
