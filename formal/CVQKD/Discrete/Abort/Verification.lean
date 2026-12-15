import CVQKD.Discrete.Projection.Security
import CVQKD.Security.OutputProperties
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

/-- The announced seed and Bob's tag remain public on a mismatch. -/
def rejectTag {Z : Type*} (p : V → ℝ) (v : V → Z → Tag) (a b : Z) (i : V × Tag) : ℝ :=
  if v i.1 a ≠ v i.1 b ∧ v i.1 b = i.2 then p i.1 else 0

theorem verify_partition {Z : Type*} (p : V → ℝ) (hp : ProbabilityWeights p)
    (v : V → Z → Tag) (a b : Z) :
    (∑ i, verifyWeight p v a b i) + (∑ i, rejectTag p v a b i) = 1 := by
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, ← hp.2]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j a = v j b <;> simp [verifyWeight, rejectTag, h]

variable {Z : Type*} [Fintype Z] (B : FiniteClassicalKernel X ((Z × Z) × J))

def rejectedVerification (p : V → ℝ) (v : V → Z → Tag) (i : J × V × Tag) (x : X) : ℝ :=
  ∑ ab : Z × Z, B.weight (ab,i.1) x * rejectTag p v ab.1 ab.2 i.2

theorem verified_partition (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag) (x : X) :
    (∑ i, (verified B p hp v).weight i x) + (∑ i, rejectedVerification B p v i x) =
    ∑ i, B.weight i x := by
  unfold rejectedVerification
  rw [Finset.sum_comm (s := (Finset.univ : Finset (J × V × Tag)))]
  conv_lhs => lhs; rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ab _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [verified, ← Finset.mul_sum, ← mul_add, verify_partition p hp, mul_one]

end CVQKD.Discrete
