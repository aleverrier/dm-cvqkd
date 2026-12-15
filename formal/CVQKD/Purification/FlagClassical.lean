import CVQKD.Purification.Recovery
import CVQKD.TraceClass.OutputAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.TraceClass Matrix
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def flagDiagonalSubmodule : Submodule ℂ (TC (Blocks J E)) where
  carrier := FlagDiagonal
  zero_mem' := by intro j k _; exact map_zero (crossMap (coord (F := E) j) (coord (F := E) k))
  add_mem' := by
    intro T S hT hS j k hjk
    rw [block_add, hT j k hjk, hS j k hjk, add_zero]
  smul_mem' := by
    intro c T hT j k hjk
    rw [block_smul, hT j k hjk]
    apply Subtype.ext
    exact smul_zero c

def outputFlagDiagonalSubmodule : Submodule ℂ (TC (Blocks I (Blocks J E))) where
  carrier := OutputFlagDiagonal
  zero_mem' := by
    intro a b
    change block 0 a b ∈ flagDiagonalSubmodule
    rw [show block (0 : TC (Blocks I (Blocks J E))) a b = 0 from
      map_zero (crossMap (coord (F := Blocks J E) a) (coord (F := Blocks J E) b))]
    exact Submodule.zero_mem _
  add_mem' := by
    intro T S hT hS a b
    rw [block_add]
    exact flagDiagonalSubmodule.add_mem (hT a b) (hS a b)
  smul_mem' := by
    intro c T hT a b
    rw [block_smul]
    exact flagDiagonalSubmodule.smul_mem c (hT a b)

theorem localCross_flagDiagonal (A B : Matrix I I ℂ) (T : TC (Blocks I (Blocks J E)))
    (hT : OutputFlagDiagonal T) : OutputFlagDiagonal (localCross A B T) := by
  intro l m
  rw [block_localCross]
  exact flagDiagonalSubmodule.sum_mem (fun a _ => flagDiagonalSubmodule.sum_mem
    (fun b _ => flagDiagonalSubmodule.smul_mem _ (hT a b)))

theorem tensorTC_flagDiagonal (A : Matrix I I ℂ) (zeta : TC (Blocks J E)) (hz : FlagDiagonal zeta) :
    OutputFlagDiagonal (tensorTC A zeta) := by
  intro a b
  rw [block_tensorTC]
  exact flagDiagonalSubmodule.smul_mem _ hz

theorem choiMap_flagDiagonal (T : TC (Blocks I (Blocks J E))) (hT : OutputFlagDiagonal T)
    (X : Matrix I I ℂ) : FlagDiagonal (choiMap T X) := by
  rw [choiMap_apply]
  exact flagDiagonalSubmodule.sum_mem (fun a _ => flagDiagonalSubmodule.sum_mem
    (fun b _ => flagDiagonalSubmodule.smul_mem _ (hT a b)))

theorem recovery_flagDiagonal [DecidableEq I] (sigma : TC (Blocks I (Blocks J E)))
    (hs : OutputFlagDiagonal sigma) (zeta : TC (Blocks J E)) (hz : FlagDiagonal zeta)
    (X : Matrix I I ℂ) : FlagDiagonal (recoveryMatrixMap sigma zeta X) := by
  apply choiMap_flagDiagonal
  exact outputFlagDiagonalSubmodule.add_mem (localCross_flagDiagonal _ _ sigma hs)
    (tensorTC_flagDiagonal _ zeta hz)

/-- A definite flag-basis fallback, used on every unused Schmidt direction. -/
def flagFallback (j : J) (e : E) : TC (Blocks J E) :=
  crossMap (TraceClass.insert (F := E) j) (TraceClass.insert (F := E) j) (rankOneTC e e)

theorem flagFallback_positive (j : J) (e : E) : (flagFallback j e).val.IsPositive :=
  (InnerProductSpace.isPositive_rankOne_self e).conj_adjoint (TraceClass.insert (F := E) j)

theorem flagFallback_trace (j : J) (e : E) (he : ‖e‖ = 1) : trace (flagFallback j e) = 1 := by
  rw [flagFallback, trace_insertSame, trace_rankOneTC, inner_self_eq_norm_sq_to_K, he]
  norm_num

theorem flagFallback_diagonal (j : J) (e : E) : FlagDiagonal (flagFallback j e) := by
  classical
  intro a b hab
  rw [flagFallback, block_insertCross]
  split_ifs with ha hb
  · exact (hab (ha.trans hb.symm)).elim
  all_goals rfl

end CVQKD.Purification
