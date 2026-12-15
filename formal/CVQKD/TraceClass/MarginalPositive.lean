import CVQKD.TraceClass.PartialTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I H F : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [DecidableEq I] [CompleteSpace H] in
/-- Any finite compression of a positive Hilbert-space operator is PSD. -/
theorem familyMatrix_positive {T : H →L[ℂ] H} (hT : T.IsPositive) (v : I → H) :
    Matrix.PosSemidef (fun a b => inner ℂ (v a) (T (v b))) := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext a b
    change conj (inner ℂ (v b) (T (v a))) = inner ℂ (v a) (T (v b))
    rw [inner_conj_symm]
    exact hT.isSymmetric (v a) (v b)
  · intro z
    have h := hT.inner_nonneg_right (∑ i, z i • v i)
    convert h using 1
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, map_sum, map_smul, inner_sum, sum_inner,
      inner_smul_left, inner_smul_right, Finset.mul_sum, RCLike.star_def]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

omit [DecidableEq I] in
theorem marginal_eq_basis {κ : Type*} (b : HilbertBasis κ ℂ F) (T : TC (Blocks I F)) (a c : I) :
    marginal T a c = ∑' j, inner ℂ (insert a (b j)) (T.val (insert c (b j))) := by
  rw [marginal_apply, trace_eq_basis b]
  simp only [traceIn, block_apply, insert_inner]

/-- Positivity of the partial trace over an arbitrary complete Hilbert space.
No rank bound or spectral representation of the output operator is used. -/
theorem marginal_positive (T : TC (Blocks I F)) (hT : T.val.IsPositive) :
    (marginal T).PosSemidef := by
  let b := chosenBasis F
  let Q : basisIndex F → Matrix I I ℂ := fun j a c =>
    inner ℂ (insert a (b j)) (T.val (insert c (b j)))
  have hs : Summable Q := by
    apply Pi.summable.mpr
    intro a
    apply Pi.summable.mpr
    intro c
    simpa only [Q, insert_inner, block_apply] using diagonal_summable b (block T a c).property
  have he : marginal T = ∑' j, Q j := by
    ext a c
    rw [marginal_eq_basis b, tsum_apply hs, tsum_apply (Pi.summable.mp hs a)]
  rw [he, ← nonneg_iff_posSemidef]
  apply tsum_nonneg
  intro j
  exact (familyMatrix_positive hT (fun a => insert a (b j))).nonneg

end CVQKD.TraceClass
