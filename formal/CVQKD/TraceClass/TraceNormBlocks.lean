import CVQKD.TraceClass.TraceNormMap
import CVQKD.TraceClass.OutputAction

/-! Actual trace norm of finite classical flag blocks, with arbitrary Hilbert
entries. All sums are finite and no completeness in operator norm is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def diagonalBlock (j : J) : HermitianTC (Blocks J E) →L[ℝ] HermitianTC E :=
  sandwichCLM (coord j)

@[simp] theorem diagonalBlock_toTC (j : J) (T : HermitianTC (Blocks J E)) :
    toTC (diagonalBlock j T) = block (toTC T) j j := rfl

theorem diagonalBlock_positive (j : J) {T : HermitianTC (Blocks J E)} (hT : Positive T) :
    Positive (diagonalBlock j T) := by
  change (block (toTC T) j j).val.IsPositive
  exact hT.conj_adjoint (coord j)

set_option maxHeartbeats 800000 in
theorem diagonalBlock_norm_le (j : J) (T : HermitianTC (Blocks J E)) :
    ‖diagonalBlock j T‖ ≤ ‖T‖ := by
  have hc : ‖coord (F := E) j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa only [one_mul, coord_apply] using PiLp.norm_apply_le x j
  have h := sandwichMap_contraction (H := Blocks J E) (G := E) (coord (F := E) j) hc T
  have he : diagonalBlock j T = sandwichMap (coord (F := E) j) T := rfl
  rw [he]
  exact h

theorem diagonalBlock_norm_sub_le (j : J) (T S : HermitianTC (Blocks J E)) :
    ‖diagonalBlock j T - diagonalBlock j S‖ ≤ ‖T - S‖ := by
  rw [← map_sub]
  exact diagonalBlock_norm_le j _

private def blockInsertIsometry (j : J) : E →ₗᵢ[ℂ] Blocks J E :=
  (TraceClass.insert j).toLinearMap.isometryOfInner (fun e f => by
    classical
    simp [insert_apply])

private theorem blockInsertIsometry_clm (j : J) :
    (blockInsertIsometry (E := E) j).toContinuousLinearMap = TraceClass.insert j := rfl

/-- Assemble actual operators in definite classical flag blocks. -/
def diagonalAssembly (T : J → HermitianTC E) : HermitianTC (Blocks J E) :=
  ∑ j, sandwichMap (TraceClass.insert j) (T j)

def diagonalAssemblyCLM : (J → HermitianTC E) →L[ℝ] HermitianTC (Blocks J E) :=
  ∑ j : J, (sandwichCLM (TraceClass.insert j)).comp (ContinuousLinearMap.proj j)

@[simp] theorem diagonalAssemblyCLM_apply (T : J → HermitianTC E) :
    diagonalAssemblyCLM T = diagonalAssembly T := by
  simp only [diagonalAssemblyCLM, _root_.sum_apply, comp_apply,
    ContinuousLinearMap.proj_apply]
  rfl

@[simp] theorem diagonalAssembly_sub (T S : J → HermitianTC E) :
    diagonalAssembly (fun j => T j - S j) = diagonalAssembly T - diagonalAssembly S := by
  simp only [diagonalAssembly, map_sub, Finset.sum_sub_distrib]

@[simp] theorem block_diagonalAssembly (T : J → HermitianTC E) (a b : J) :
    block (toTC (diagonalAssembly T)) a b = if a = b then toTC (T a) else 0 := by
  classical
  simp only [diagonalAssembly, map_sum, sandwichMap, liftPositive_toTC, block_sum]
  simp [block_insertCross, eq_comm]

@[simp] theorem diagonalBlock_diagonalAssembly (T : J → HermitianTC E) (j : J) :
    diagonalBlock j (diagonalAssembly T) = T j := by
  apply operator_injective
  change (block (toTC (diagonalAssembly T)) j j).val = (toTC (T j)).val
  rw [block_diagonalAssembly, if_pos rfl]

theorem diagonalAssembly_flagDiagonal (T : J → HermitianTC E) :
    FlagDiagonal (toTC (diagonalAssembly T)) := by
  intro a b hab
  rw [block_diagonalAssembly, if_neg hab]

theorem diagonalAssembly_positive (T : J → HermitianTC E) (hT : ∀ j, Positive (T j)) :
    Positive (diagonalAssembly T) := by
  unfold diagonalAssembly Positive
  rw [map_sum]
  exact isPositive_sum Finset.univ (fun j _ => sandwichMap_positive _ (hT j))

theorem diagonalAssembly_positive_iff (T : J → HermitianTC E) :
    Positive (diagonalAssembly T) ↔ ∀ j, Positive (T j) := by
  refine ⟨fun h j => ?_, diagonalAssembly_positive T⟩
  simpa only [diagonalBlock_diagonalAssembly] using diagonalBlock_positive j h

theorem realTrace_eq_sum_diagonalBlock (T : HermitianTC (Blocks J E)) :
    realTrace T = ∑ j, realTrace (diagonalBlock j T) := by
  have h := congrArg Complex.re (trace_eq_sum_block (toTC T))
  change (trace (toTC T)).re = ∑ j, (trace (toTC (diagonalBlock j T))).re
  simp only [diagonalBlock_toTC]
  simpa only [Complex.re_sum] using h

@[simp] theorem diagonalAssembly_trace (T : J → HermitianTC E) :
    realTrace (diagonalAssembly T) = ∑ j, realTrace (T j) := by
  rw [realTrace_eq_sum_diagonalBlock]
  simp only [diagonalBlock_diagonalAssembly]

/-- Exact additive trace norm of classical blocks, without a flag factor. -/
@[simp] theorem diagonalAssembly_norm (T : J → HermitianTC E) :
    ‖diagonalAssembly T‖ = ∑ j, ‖T j‖ := by
  apply le_antisymm
  · calc
      _ ≤ ∑ j, ‖sandwichMap (TraceClass.insert j) (T j)‖ := by
        change ‖∑ j, sandwichMap (TraceClass.insert j) (T j)‖ ≤ _
        exact norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        have h := sandwichMap_isometry_norm (blockInsertIsometry j) (T j)
        rw [blockInsertIsometry_clm] at h
        exact h
  · apply le_traceNorm
    intro A B hA hB hT
    have hj (j : J) : ‖T j‖ ≤
        realTrace (diagonalBlock j A) + realTrace (diagonalBlock j B) := by
      apply traceNorm_le_decomposition (diagonalBlock_positive j hA) (diagonalBlock_positive j hB)
      rw [← map_sub, ← hT, diagonalBlock_diagonalAssembly]
    calc
      _ ≤ ∑ j, (realTrace (diagonalBlock j A) + realTrace (diagonalBlock j B)) :=
        Finset.sum_le_sum (fun j _ => hj j)
      _ = _ := by rw [Finset.sum_add_distrib, ← realTrace_eq_sum_diagonalBlock,
        ← realTrace_eq_sum_diagonalBlock]

theorem diagonalAssembly_of_flagDiagonal (T : HermitianTC (Blocks J E))
    (hT : FlagDiagonal (toTC T)) : diagonalAssembly (fun j => diagonalBlock j T) = T := by
  apply operator_injective
  have he : toTC (diagonalAssembly (fun j => diagonalBlock j T)) = toTC T := by
    apply block_ext
    intro a b
    rw [block_diagonalAssembly]
    split_ifs with hab
    · subst b
      rfl
    · exact (hT a b hab).symm
  exact congrArg (fun S : TC (Blocks J E) => S.val) he

theorem flagDiagonal_norm (T : HermitianTC (Blocks J E)) (hT : FlagDiagonal (toTC T)) :
    ‖T‖ = ∑ j, ‖diagonalBlock j T‖ := by
  rw [← diagonalAssembly_norm, diagonalAssembly_of_flagDiagonal T hT]

/-- Discard only the finite register, retaining the entire arbitrary Hilbert E. -/
def discardFlag : HermitianTC (Blocks J E) →ₗ[ℝ] HermitianTC E :=
  liftPositive traceFinite traceFinite_positive

@[simp] theorem discardFlag_toTC (T : HermitianTC (Blocks J E)) :
    toTC (discardFlag T) = traceFinite (toTC T) := rfl

theorem discardFlag_positive {T : HermitianTC (Blocks J E)} (hT : Positive T) :
    Positive (discardFlag T) := traceFinite_positive (toTC T) hT

@[simp] theorem discardFlag_trace (T : HermitianTC (Blocks J E)) :
    realTrace (discardFlag T) = realTrace T :=
  congrArg Complex.re (traceFinite_trace (toTC T))

theorem discardFlag_norm_le (T : HermitianTC (Blocks J E)) : ‖discardFlag T‖ ≤ ‖T‖ := by
  have h := positiveMap_norm_le discardFlag (fun _ h => discardFlag_positive h)
    (k := 1) zero_le_one (fun A _ => by rw [discardFlag_trace, one_mul]) T
  simpa only [one_mul] using h

def discardFlagCLM : HermitianTC (Blocks J E) →L[ℝ] HermitianTC E :=
  discardFlag.mkContinuous 1 (fun T => by simpa only [one_mul] using discardFlag_norm_le T)

@[simp] theorem discardFlag_diagonalAssembly (T : J → HermitianTC E) :
    discardFlag (diagonalAssembly T) = ∑ j, T j := by
  apply operator_injective
  change (traceFinite (toTC (diagonalAssembly T))).val = operator (∑ j, T j)
  have he : traceFinite (toTC (diagonalAssembly T)) = ∑ j, toTC (T j) := by
    simp only [traceFinite, LinearMap.sum_apply]
    change (∑ j, block (toTC (diagonalAssembly T)) j j) = _
    simp only [block_diagonalAssembly, ite_true]
  rw [he, map_sum, Submodule.coe_sum]
  rfl

end CVQKD.TraceClass.HermitianTC
