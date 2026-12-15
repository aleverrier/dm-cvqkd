import CVQKD.Discrete.Protocol.Reduction
import CVQKD.Security.PublicKeys
import CVQKD.Security.ClassicalRefinement
import CVQKD.Parallel.Extraction.Composition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

variable {X J Z V Tag : Type*} [MeasurableSpace X] [Fintype J] [Fintype Z]
  [Fintype V] [Fintype Tag] [DecidableEq Tag]

/-- A fresh public verification seed and the public tag. The input pair is
already fixed before drawing this seed. -/
def verifyWeight (p : V → ℝ) (v : V → Z → Tag) (a b : Z) (i : V × Tag) : ℝ :=
  if v i.1 a = v i.1 b ∧ v i.1 b = i.2 then p i.1 else 0

omit [Fintype Z] in
theorem verify_total (p : V → ℝ) (v : V → Z → Tag) (a b : Z) :
    (∑ i, verifyWeight p v a b i) =
      ∑ j, p j * if v j a = v j b then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j a = v j b <;> simp [verifyWeight,h]

omit [Fintype Z] in
theorem verify_le (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag) (a b : Z) :
    (∑ i, verifyWeight p v a b i) ≤ 1 := by
  rw [verify_total]
  refine le_trans ?_ hp.2.le
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> simp [hp.1 j]

/-- Arbitrary finite public transcript J and raw guesses Z × Z, in Alice,
Bob order. Missing weight aborts. The transcript gains both seed and tag. -/
def verified (R : FiniteClassicalKernel X ((Z × Z) × J))
    (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag) :
    FiniteClassicalKernel X ((Z × Z) × (J × V × Tag)) where
  weight i x := R.weight (i.1,i.2.1) x * verifyWeight p v i.1.1 i.1.2 i.2.2
  measurable _ := (R.measurable _).mul_const _
  nonneg i x := mul_nonneg (R.nonneg _ x) (by unfold verifyWeight; split <;> simp [hp.1])
  total_le_one x := by
    refine le_trans ?_ (R.total_le_one x)
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro ab _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro j _
    dsimp only
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (R.nonneg _ _) (verify_le p hp v ab.1 ab.2)

variable [DecidableEq Z]

def errorWeight (i : (Z × Z) × J) : ℝ := if i.1.1 = i.1.2 then 0 else 1

theorem verified_errors (R : FiniteClassicalKernel X ((Z × Z) × J))
    (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag)
    (hv : TwoUniversal p v) (x : X) :
    ∑ i, errorWeight i * (verified R p hp v).weight i x ≤ (Fintype.card Tag : ℝ)⁻¹ := by
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity : 0 ≤ (Fintype.card Tag : ℝ)⁻¹)
    (R.total_le_one x))
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro ab _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : ab.1 = ab.2
  · simp only [errorWeight,h,if_true,zero_mul,Finset.sum_const_zero]
    exact mul_nonneg (R.nonneg _ _) (by positivity)
  simp only [errorWeight,h,if_false,one_mul,verified,← Finset.mul_sum,verify_total]
  exact mul_le_mul_of_nonneg_left (hv _ _ h) (R.nonneg _ _)

end CVQKD.Discrete
