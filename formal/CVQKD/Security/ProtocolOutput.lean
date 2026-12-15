import CVQKD.Security.ProtocolAbort
import CVQKD.Security.ClassicalProducts

/-! Literal finite classical outputs under the stipulated ideal authenticated
delivery of the protocol messages. The accept flag and absent keys are explicit;
the ideal retains the exact stage-specific abort transcript and Eve blocks.
This is an output-state model, not an arbitrary interactive-resource theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation.ReconciliationProtocol
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : ReconciliationProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

abbrev AcceptedKeyLabel (F K : Type*) :=
  (F × (K × K)) × P.PublicTranscript

abbrev KeyOutputLabel (F K : Type*) :=
  P.AbortTranscript ⊕ P.AcceptedKeyLabel F K

/-- The sum constructor is a publicly visible abort/accept flag. -/
def outputAcceptFlag : P.KeyOutputLabel F K → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

def outputAliceKey : P.KeyOutputLabel F K → Option K :=
  Sum.elim (fun _ => none) (fun j => some j.1.2.1)

def outputBobKey : P.KeyOutputLabel F K → Option K :=
  Sum.elim (fun _ => none) (fun j => some j.1.2.2)

/-- Alice hashes her actual decoded guess, Bob hashes his fresh raw target,
and both use the same independent public PA seed. All public messages remain. -/
def actualKeyBlocks (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : P.AcceptedKeyLabel F K → HermitianTC E :=
  fun j => publicJointBlocks p hash
    (fun zz => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,j.2))) j.1

/-- The ideal uses one correlated uniform pair and the actual accepted
public-transcript/Eve marginal, at its unchanged subnormalised mass. -/
def idealKeyBlocks (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : P.AcceptedKeyLabel F K → HermitianTC E :=
  fun j => publicJointIdealBlocks p hash
    (fun zz => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,j.2))) j.1

def actualAcceptedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.AcceptedKeyLabel F K) E) :=
  diagonalAssembly (P.actualKeyBlocks p hash w)

def idealAcceptedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.AcceptedKeyLabel F K) E) :=
  diagonalAssembly (P.idealKeyBlocks p hash w)

def actualFlaggedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.KeyOutputLabel F K) E) :=
  withAbort (P.abortKernel.mapDensity w (recordMeasure n)) (P.actualKeyBlocks p hash w)

def idealFlaggedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.KeyOutputLabel F K) E) :=
  withAbort (P.abortKernel.mapDensity w (recordMeasure n)) (P.idealKeyBlocks p hash w)

omit [SeparableSpace E] in
/-- Adding the identical actual abort branch leaves distinguishing distance
exactly unchanged. No conditional state or fixed replacement Eve state occurs. -/
theorem actualFlagged_distance_eq_accepted (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    ‖P.actualFlaggedKeyState p hash w - P.idealFlaggedKeyState p hash w‖ =
      ‖P.actualAcceptedKeyState p hash w - P.idealAcceptedKeyState p hash w‖ :=
  withAbort_distance _ _ _

omit [SeparableSpace E] in
/-- Exact trace-norm regrouping retains the entire transcript. -/
theorem actualAccepted_distance_eq_joint (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    ‖P.actualAcceptedKeyState p hash w - P.idealAcceptedKeyState p hash w‖ =
      ‖publicJointState p hash (P.decodedBlocks w) -
        publicJointIdeal p hash (P.decodedBlocks w)‖ :=
  publicJoint_transcript_distance p hash
    (fun zz Q => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,Q)))

/-- Marginalising Alice's literal flat output register, with all messages and
the public PA seed retained in the established Bob-state presentation. -/
def actualOutputBobMarginal (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    HermitianTC (CVQKD.TraceClass.Blocks (F × K)
      (CVQKD.TraceClass.Blocks P.PublicTranscript E)) :=
  diagonalAssembly (fun fb => diagonalAssembly (fun Q =>
    ∑ a, diagonalBlock ((fb.1,(a,fb.2)),Q) (P.actualAcceptedKeyState p hash w)))

/-- This equality follows from the actual decoded kernel; it is not an
extra compatibility premise imposed on the security theorem. -/
theorem actualOutputBobMarginal_eq (p : F → ℝ) (hash : F → RawTargets n → K)
    {w : Records n → HermitianTC E} (hi : Integrable w (recordMeasure n))
    (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    P.actualOutputBobMarginal p hash w =
      publicSeedState p hash (fun z => diagonalAssembly (fun Q =>
        P.acceptedKernel.mapDensity w (recordMeasure n) (z,Q))) := by
  rw [← P.actual_joint_bob_marginal p hash hi hp]
  exact publicJoint_transcript_bobMarginal p hash
    (fun zz Q => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,Q)))

/-- Probability of unequal final keys, summed from the actual output blocks. -/
def actualOutputMismatchMass (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : ℝ :=
  ∑ j : P.AcceptedKeyLabel F K,
    if j.1.2.1 = j.1.2.2 then 0 else realTrace (P.actualKeyBlocks p hash w j)

omit [SeparableSpace E] in
theorem actualOutputMismatchMass_eq (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    P.actualOutputMismatchMass p hash w = publicMismatchMass p hash (P.decodedBlocks w) := by
  exact publicJoint_transcript_mismatch p hash
    (fun zz Q => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,Q)))

theorem actualOutputMismatchMass_le (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    P.actualOutputMismatchMass p hash w ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [P.actualOutputMismatchMass_eq]
  exact P.actual_final_mismatch_mass_le p hp hash hi hwp hm

omit [Fintype K] in
theorem actualKeyBlocks_positive (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (j : P.AcceptedKeyLabel F K) : Positive (P.actualKeyBlocks p hash w j) :=
  (pairHash_positive (hash j.1.1) _
    (fun zz => P.decodedKernel.mapDensity_positive hi hwp (zz.1,(zz.2,j.2))) j.1.2).smul
      (hp.1 j.1.1)

theorem actualFlaggedKeyState_positive (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    Positive (P.actualFlaggedKeyState p hash w) := by
  apply diagonalAssembly_positive
  intro j
  cases j with
  | inl a => exact P.abortKernel.mapDensity_positive hi hwp a
  | inr b => exact P.actualKeyBlocks_positive p hp hash hi hwp b

end CVQKD.Parallel.Reconciliation.ReconciliationProtocol
