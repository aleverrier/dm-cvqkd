import CVQKD.TraceClass.Choi

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap
variable {I J E F : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A bounded map acts on the Hilbert output in every finite-register entry. -/
def onOutput (A : E →L[ℂ] F) : Blocks I E →L[ℂ] Blocks I F :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => F)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => A ∘L coord i)

omit [Fintype I] [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem onOutput_apply (A : E →L[ℂ] F) (v : Blocks I E) (i : I) :
    onOutput A v i = A (v i) := rfl

theorem onOutput_adjoint (A : E →L[ℂ] F) :
    (onOutput (I := I) A).adjoint = onOutput A.adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left]
  simp only [PiLp.inner_apply, onOutput_apply, adjoint_inner_left]

theorem onOutput_insert (A : E →L[ℂ] F) (i : I) (f : E) :
    onOutput A (insert i f) = insert i (A f) := by
  classical
  ext a
  by_cases h : a = i <;> simp [onOutput_apply, insert_apply, h]

theorem block_outputCross (A B : E →L[ℂ] F) (T : TC (Blocks I E)) (a b : I) :
    block (crossMap (onOutput A) (onOutput B) T) a b = crossMap A B (block T a b) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro f
  simp only [block_apply, crossMap_val, comp_apply, onOutput_adjoint,
    onOutput_insert, onOutput_apply]

theorem block_insertCross [DecidableEq I] (a b i j : I) (T : TC F) :
    block (crossMap (insert a) (insert b) T) i j =
      if i = a then if j = b then T else 0 else 0 := by
  classical
  by_cases hi : i = a <;> by_cases hj : j = b
  all_goals
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro f
    simp [block_apply, crossMap_val, comp_apply, insert_adjoint, coord_apply, insert_apply, hi, hj, eq_comm]
  split_ifs <;> simp_all

theorem trace_insertSame (a : I) (T : TC F) : trace (crossMap (insert a) (insert a) T) = trace T := by
  classical
  rw [trace_eq_sum_block, Finset.sum_eq_single a]
  · rw [block_insertCross, if_pos rfl, if_pos rfl]
  · intro b _ hba
    rw [block_insertCross, if_neg hba, map_zero]
  · simp

/-- Attach a definite classical flag, retaining the entire E operator. -/
def tag (j : J) : TC (Blocks I E) →ₗ[ℂ] TC (Blocks I (Blocks J E)) :=
  crossMap (onOutput (insert (F := E) j)) (onOutput (insert (F := E) j))

theorem tag_positive (j : J) (T : TC (Blocks I E)) (hT : T.val.IsPositive) :
    (tag j T).val.IsPositive := hT.conj_adjoint (onOutput (I := I) (insert (F := E) j))

theorem marginal_tag (j : J) (T : TC (Blocks I E)) : marginal (tag j T) = marginal T := by
  ext a b
  change trace (block (crossMap (onOutput (insert j)) (onOutput (insert j)) T) a b) = _
  rw [block_outputCross, trace_insertSame]
  rfl

/-- A classical flag means every off-diagonal flag block vanishes. -/
def FlagDiagonal (T : TC (Blocks J E)) : Prop := ∀ j k, j ≠ k → block T j k = 0

def OutputFlagDiagonal (T : TC (Blocks I (Blocks J E))) : Prop :=
  ∀ a b, FlagDiagonal (block T a b)

theorem tag_flagDiagonal (j : J) (T : TC (Blocks I E)) : OutputFlagDiagonal (tag j T) := by
  classical
  intro a b k l hkl
  change block (block (crossMap (onOutput (insert j)) (onOutput (insert j)) T) a b) k l = 0
  rw [block_outputCross, block_insertCross]
  split_ifs with hk hl
  · exact (hkl (hk.trans hl.symm)).elim
  all_goals rfl

end CVQKD.TraceClass
