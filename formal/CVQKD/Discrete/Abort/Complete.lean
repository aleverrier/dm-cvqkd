import CVQKD.Discrete.Abort.Flagged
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

variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]

/-- The measured source has unit mass, so a valid attack always has a
nonzero Eve space. -/
theorem eve_nontrivial (C : Constellation m) (N : BlockChannel n E) : Nontrivial E := by
  by_contra! h
  have hz : ∀ z, fullData C N z = 0 := by
    intro z
    apply operator_injective
    ext x
    exact Subsingleton.elim _ _
  have := fullData_mass C N
  simp [hz] at this

/-- Security of the two literal flagged outputs on Eve and the full
transcripts. Both have total trace one. Only the common accepted key
is replaced by a uniform one in the ideal protocol. -/
def DiscreteSecurity (C : Constellation m) (N : BlockChannel n E)
    (D : Code n m t q) (T : ScoreTest n m l)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)
    (p : F → ℝ) (h : F → RawTargets n → Key) (error : ℝ) : Prop :=
  let B := D.checked T w hw tag
  let L := D.abort T w hw tag
  let real := realOutput B L p h (fullData C N) (sampleMeasure n m)
  let ideal := idealOutput B L p h (fullData C N) (sampleMeasure n m)
  Positive real ∧ Positive ideal ∧ realTrace real = 1 ∧ realTrace ideal = 1 ∧
    (1 / 2 : ℝ) * ‖real - ideal‖ ≤ error

theorem security_of_jointError [Nonempty Key] (C : Constellation m) (N : BlockChannel n E)
    (D : Code n m t q) (T : ScoreTest n m l)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) {error : ℝ}
    (hb : jointError p h (rawPair (D.checked T w hw tag) (sampleMeasure n m)
      (fullData C N)) (fun _ : Unit => 0) ≤ error) :
    DiscreteSecurity C N D T w hw tag p h error := by
  let B := D.checked T w hw tag
  let L := D.abort T w hw tag
  have hi := integrable_fullData C N
  have hq : ∀ᵐ z ∂sampleMeasure n m, Positive (fullData C N z) :=
    Eventually.of_forall (fullData_positive C N)
  have hpos := flagged_positive B L p h _ _ hp hi hq
  have htr := flagged_masses B L p h _ _ hp (D.partition T w hw tag) hi hq
  rw [fullData_mass] at htr
  exact ⟨hpos.1,hpos.2,htr.1,htr.2,(flagged_distance B L p h _ _).trans_le hb⟩

end CVQKD.Discrete
