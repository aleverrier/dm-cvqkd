import CVQKD.Security.ProtocolOutput

/-! Positivity, actual retained marginals and exact total mass for the literal
joint-key/abort state. These establish that the distance endpoint compares
physical subnormalised states and that no abort mass is silently discarded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem correlatedIdeal_positive (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) (ab : K × K) : Positive (correlatedIdeal ρ ab) := by
  rw [correlatedIdeal_apply]
  split_ifs
  · apply Positive.smul
    · unfold Positive
      rw [map_sum]
      exact ContinuousLinearMap.isPositive_sum _ (fun ab _ => hρ ab)
    · positivity
  · exact ContinuousLinearMap.isPositive_zero

theorem correlatedIdeal_trace [Nonempty K] (ρ : K × K → HermitianTC E) :
    realTrace (diagonalAssembly (correlatedIdeal ρ)) = ∑ ab, realTrace (ρ ab) := by
  simp only [diagonalAssembly_trace, Fintype.sum_prod_type, correlatedIdeal_apply]
  rw [Finset.sum_comm]
  simp only [apply_ite realTrace, map_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, map_smul, smul_eq_mul, map_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)), one_mul]

theorem publicJointState_trace (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    realTrace (publicJointState p h ρ) = ∑ zz, realTrace (ρ zz) := by
  rw [publicJointState, diagonalAssembly_trace, Fintype.sum_prod_type]
  simp only [publicJointBlocks, map_smul, smul_eq_mul, ← Finset.mul_sum,
    ← map_sum, pairHash, sum_pushforward]
  rw [← Finset.sum_mul, hp.2, one_mul, map_sum]

theorem publicJointIdeal_trace [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    realTrace (publicJointIdeal p h ρ) = ∑ zz, realTrace (ρ zz) := by
  have he (f : F) : (∑ ab, realTrace (correlatedIdeal (pairHash (h f) ρ) ab)) =
      ∑ zz, realTrace (ρ zz) := by
    rw [← diagonalAssembly_trace, correlatedIdeal_trace, ← map_sum, pairHash,
      sum_pushforward, map_sum]
  simp only [publicJointIdeal, diagonalAssembly_trace, Fintype.sum_prod_type,
    publicJointIdealBlocks, map_smul, smul_eq_mul, ← Finset.mul_sum]
  simp only [Fintype.sum_prod_type] at he
  simp_rw [he]
  rw [← Finset.sum_mul, hp.2, one_mul]

omit [Fintype F] in
/-- Uniform correlated keys tensor the literal accepted retained marginal. -/
theorem publicJointIdealBlocks_actual_retained (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → HermitianTC E) (f : F) (a b : K) :
    publicJointIdealBlocks p h ρ (f,(a,b)) = if a = b then
      (Fintype.card K : ℝ)⁻¹ • ∑ ab, publicJointBlocks p h ρ (f,ab) else 0 := by
  simp only [publicJointIdealBlocks_actual_marginal, publicJointBlocks,
    ← Finset.smul_sum, pairHash, sum_pushforward]
  split_ifs
  · exact smul_comm _ _ _
  · rfl

theorem publicJointIdeal_transcript_trace {C : Type*} [Fintype C]
    (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → C → HermitianTC E) :
    realTrace (diagonalAssembly (fun jc : (F × (K × K)) × C =>
      publicJointIdealBlocks p h (fun zz => ρ zz jc.2) jc.1)) =
      realTrace (publicJointIdeal p h (fun zz => diagonalAssembly (ρ zz))) := by
  simp only [publicJointIdeal, publicJointIdealBlocks_assembled,
    diagonalAssembly_trace, Fintype.sum_prod_type]

omit [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K] in
theorem withAbort_trace {A J : Type*} [Fintype A] [Fintype J]
    (abort : A → HermitianTC E) (accepted : J → HermitianTC E) :
    realTrace (withAbort abort accepted) =
      (∑ a, realTrace (abort a)) + realTrace (diagonalAssembly accepted) := by
  simp only [withAbort, diagonalAssembly_trace, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]

end CVQKD.Security
namespace CVQKD.Parallel.Reconciliation.ReconciliationProtocol
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

theorem decodedBlocks_trace {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    (∑ zz, realTrace (P.decodedBlocks w zz)) =
      ∑ i, realTrace (P.acceptedKernel.mapDensity w (recordMeasure n) i) := by
  have he : (∑ zz, realTrace (P.decodedBlocks w zz)) =
      ∑ z, realTrace (bobMarginal (P.decodedBlocks w) z) := by
    simp only [bobMarginal, map_sum, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [he, P.decodedBlocks_bobMarginal hi hp]
  simp only [diagonalAssembly_trace, Fintype.sum_prod_type]

theorem actualAcceptedKeyState_trace (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (P.actualAcceptedKeyState p hash w) =
      ∑ i, realTrace (P.acceptedKernel.mapDensity w (recordMeasure n) i) := by
  have he := publicJoint_transcript_trace p hash
    (fun zz Q => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,Q)))
  change realTrace (P.actualAcceptedKeyState p hash w) =
    realTrace (publicJointState p hash (P.decodedBlocks w)) at he
  rw [he, publicJointState_trace p hp, P.decodedBlocks_trace hi hwp]

/-- Actual acceptance and all actual abort stages exhaust the input trace. -/
theorem actualFlaggedKeyState_trace (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (P.actualFlaggedKeyState p hash w) =
      ∫ xy, realTrace (w xy) ∂recordMeasure n := by
  have hm := FiniteClassicalKernel.mapDensity_mass_partition P.acceptedKernel P.abortKernel
    P.accepted_abort_total_weight hi hwp
  rw [actualFlaggedKeyState, withAbort_trace]
  change (∑ a, realTrace (P.abortKernel.mapDensity w (recordMeasure n) a)) +
    realTrace (P.actualAcceptedKeyState p hash w) = _
  rw [P.actualAcceptedKeyState_trace p hp hash hi hwp, add_comm]
  exact hm

omit [SeparableSpace E] [Fintype F] in
/-- The perfectly correlated uniform replacement keeps the actual Q marginal. -/
theorem idealKeyBlocks_actual_retained (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) (f : F) (a b : K) (Q : P.PublicTranscript) :
    P.idealKeyBlocks p hash w ((f,(a,b)),Q) = if a = b then
      (Fintype.card K : ℝ)⁻¹ • ∑ ab, P.actualKeyBlocks p hash w ((f,ab),Q) else 0 :=
  publicJointIdealBlocks_actual_retained p hash _ f a b


theorem idealKeyBlocks_positive (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (j : P.AcceptedKeyLabel F K) : Positive (P.idealKeyBlocks p hash w j) :=
  (correlatedIdeal_positive _ (fun ab => pairHash_positive (hash j.1.1) _
    (fun zz => P.decodedKernel.mapDensity_positive hi hwp (zz.1,(zz.2,j.2))) ab) j.1.2).smul
      (hp.1 j.1.1)

theorem idealFlaggedKeyState_positive (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    Positive (P.idealFlaggedKeyState p hash w) := by
  apply diagonalAssembly_positive
  intro j
  cases j with
  | inl a => exact P.abortKernel.mapDensity_positive hi hwp a
  | inr b => exact P.idealKeyBlocks_positive p hp hash hi hwp b

theorem idealAcceptedKeyState_trace [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (P.idealAcceptedKeyState p hash w) =
      ∑ i, realTrace (P.acceptedKernel.mapDensity w (recordMeasure n) i) := by
  have he := publicJointIdeal_transcript_trace p hash
    (fun zz Q => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,Q)))
  change realTrace (P.idealAcceptedKeyState p hash w) =
    realTrace (publicJointIdeal p hash (P.decodedBlocks w)) at he
  rw [he, publicJointIdeal_trace p hp, P.decodedBlocks_trace hi hwp]

theorem idealFlaggedKeyState_trace [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    realTrace (P.idealFlaggedKeyState p hash w) =
      ∫ xy, realTrace (w xy) ∂recordMeasure n := by
  have hm := FiniteClassicalKernel.mapDensity_mass_partition P.acceptedKernel P.abortKernel
    P.accepted_abort_total_weight hi hwp
  rw [idealFlaggedKeyState, withAbort_trace]
  change (∑ a, realTrace (P.abortKernel.mapDensity w (recordMeasure n) a)) +
    realTrace (P.idealAcceptedKeyState p hash w) = _
  rw [P.idealAcceptedKeyState_trace p hp hash hi hwp, add_comm]
  exact hm

end CVQKD.Parallel.Reconciliation.ReconciliationProtocol
