import CVQKD.TraceClass.Blocks

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem trace_eq_sum_block (T : TC (Blocks I F)) : trace T = ∑ i, trace (block T i i) := by
  let b := chosenBasis F
  rw [trace_eq_basis (blockBasis b)]
  have hsum := (diagonal_summable (blockBasis b) T.property).tsum_prod
  unfold traceIn
  rw [hsum, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_eq_basis b]
  simp only [traceIn, blockBasis_apply, insert_inner, block_apply]

/-- Trace over the arbitrary Hilbert factor, with the input-first block order. -/
def marginal : TC (Blocks I F) →ₗ[ℂ] Matrix I I ℂ where
  toFun T a b := trace (block T a b)
  map_add' T S := by
    ext a b
    change trace (crossMap (coord a) (coord b) (T + S)) = _
    rw [map_add, map_add]
    rfl
  map_smul' c T := by
    ext a b
    change trace (crossMap (coord a) (coord b) (c • T)) = _
    rw [map_smul, map_smul]
    rfl

@[simp] theorem marginal_apply (T : TC (Blocks I F)) (a b : I) :
    marginal T a b = trace (block T a b) := rfl

theorem marginal_trace (T : TC (Blocks I F)) : (marginal T).trace = trace T :=
  (trace_eq_sum_block T).symm

/-- Trace over the finite register is the finite sum of diagonal blocks. -/
def traceFinite : TC (Blocks I F) →ₗ[ℂ] TC F :=
  ∑ i : I, crossMap (coord (F := F) i) (coord (F := F) i)

theorem traceFinite_trace (T : TC (Blocks I F)) : trace (traceFinite T) = trace T := by
  change trace ((∑ i, crossMap (coord i) (coord i)) T) = _
  simp only [LinearMap.sum_apply, map_sum]
  exact (trace_eq_sum_block T).symm

theorem traceFinite_positive (T : TC (Blocks I F)) (hT : T.val.IsPositive) :
    (traceFinite T).val.IsPositive := by
  have hp := isPositive_sum (T := fun i : I => coord (F := F) i ∘L T.val ∘L (coord (F := F) i).adjoint)
    Finset.univ (fun i _ => hT.conj_adjoint (coord (F := F) i))
  have he : (traceFinite T).val = ∑ i, coord i ∘L T.val ∘L (coord i).adjoint := by
    simp only [traceFinite, LinearMap.sum_apply, Submodule.coe_sum, crossMap]
    rfl
  rw [he]
  exact hp

end CVQKD.TraceClass
