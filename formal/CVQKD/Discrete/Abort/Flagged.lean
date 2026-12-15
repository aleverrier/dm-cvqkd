import CVQKD.Discrete.Abort.Refusal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}

variable (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

variable {Z A : Type*} [Fintype Z] [Fintype A]
  (B : FiniteClassicalKernel X ((Z × Z) × J)) (L : FiniteClassicalKernel X A)
  (p : F → ℝ) (h : F → Z → Key) (f : X → HermitianTC E) (ν : Measure X)

/-- The two keys are the hashes of the actual guesses. The sum type
distinguishes rejection, with its own public transcript, from acceptance. -/
def realOutput : HermitianTC (Blocks (A ⊕ ((F × Key × Key) × J)) E) :=
  withAbort (L.mapDensity f ν) fun i =>
    publicJointBlocks p h (fun ab => B.mapDensity f ν (ab,i.2)) i.1

def idealOutput : HermitianTC (Blocks (A ⊕ ((F × Key × Key) × J)) E) :=
  withAbort (L.mapDensity f ν) fun i =>
    publicJointIdealBlocks p h (fun ab => B.mapDensity f ν (ab,i.2)) i.1

theorem idealOutput_actual_marginal (seed : F) (a b : Key) (j : J) :
    diagonalBlock (Sum.inr ((seed,a,b),j)) (idealOutput B L p h f ν) =
    if a = b then p seed • ((Fintype.card Key : ℝ)⁻¹ • ∑ ab, B.mapDensity f ν (ab,j))
    else 0 := by
  rw [idealOutput,withAbort,diagonalBlock_diagonalAssembly]
  exact publicJointIdealBlocks_actual_marginal p h _ seed a b

theorem flagged_distance :
    (1 / 2 : ℝ) * ‖realOutput B L p h f ν - idealOutput B L p h f ν‖ =
      jointError p h (rawPair B ν f) (fun _ : Unit => 0) := by
  rw [realOutput, idealOutput, jointError, withAbort_distance, withAbort_distance]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (publicJoint_transcript_distance p h (fun ab j => B.mapDensity f ν (ab,j)))

variable [SeparableSpace E]

theorem flagged_masses (hp : ProbabilityWeights p) [Nonempty Key]
    (hBL : ∀ x, (∑ i, B.weight i x) + (∑ a, L.weight a x) = 1)
    (hi : Integrable f ν) (hq : ∀ᵐ x ∂ν, Positive (f x)) :
    realTrace (realOutput B L p h f ν) = ∫ x, realTrace (f x) ∂ν ∧
    realTrace (idealOutput B L p h f ν) = ∫ x, realTrace (f x) ∂ν := by
  have hm := FiniteClassicalKernel.mapDensity_mass_partition B L hBL hi hq
  conv_lhs at hm => lhs; rw [Fintype.sum_prod_type]
  constructor
  · rw [realOutput, withAbort_trace,
      publicJoint_transcript_trace p h (fun ab j => B.mapDensity f ν (ab,j)),
      publicJointState_trace p hp,add_comm]
    simp only [diagonalAssembly_trace]
    exact hm
  · rw [idealOutput, withAbort_trace,
      publicJointIdeal_transcript_trace p h (fun ab j => B.mapDensity f ν (ab,j)),
      publicJointIdeal_trace p hp,add_comm]
    simp only [diagonalAssembly_trace]
    exact hm

theorem flagged_positive (hp : ProbabilityWeights p)
    (hi : Integrable f ν) (hq : ∀ᵐ x ∂ν, Positive (f x)) :
    Positive (realOutput B L p h f ν) ∧ Positive (idealOutput B L p h f ν) := by
  constructor
  · apply diagonalAssembly_positive
    rintro (a|i)
    · exact L.mapDensity_positive hi hq a
    · exact (pairHash_positive (h i.1.1) _
        (fun ab => B.mapDensity_positive hi hq (ab,i.2)) i.1.2).smul (hp.1 _)
  · apply diagonalAssembly_positive
    rintro (a|i)
    · exact L.mapDensity_positive hi hq a
    · exact (correlatedIdeal_positive _ (fun ab => pairHash_positive (h i.1.1) _
        (fun zz => B.mapDensity_positive hi hq (zz,i.2)) ab) i.1.2).smul (hp.1 _)

end CVQKD.Discrete
