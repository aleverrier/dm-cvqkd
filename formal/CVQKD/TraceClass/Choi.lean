import CVQKD.TraceClass.LocalAction
import CVQKD.TraceClass.MarginalPositive

/-! Input-first Choi correspondence with finite input and arbitrary complete
Hilbert output. Complete positivity is tested at every finite ancillary size. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Assemble a finite block matrix of actual trace-class F operators. -/
def assemble (M : Matrix I I (TC F)) : TC (Blocks I F) :=
  ∑ a, ∑ b, crossMap (insert a) (insert b) (M a b)

@[simp] theorem block_assemble (M : Matrix I I (TC F)) (a b : I) :
    block (assemble M) a b = M a b := by
  classical
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro f
  change (assemble M).val (insert b f) a = (M a b).val f
  simp only [assemble, Submodule.coe_sum, crossMap_val, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, insert_adjoint, coord_apply, blocks_sum_apply, insert_apply]
  simp [apply_ite]

theorem assemble_block (T : TC (Blocks I F)) : assemble (fun a b => block T a b) = T := by
  apply block_ext
  intro a b
  rw [block_assemble]

/-- Input-first contraction: no transpose or conjugation of X is inserted. -/
def choiMap (J : TC (Blocks I F)) : Matrix I I ℂ →ₗ[ℂ] TC F where
  toFun X := ∑ a, ∑ b, X a b • block J a b
  map_add' X Y := by simp [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Matrix.smul_apply, smul_smul, Finset.smul_sum]

@[simp] theorem choiMap_apply (J : TC (Blocks I F)) (X : Matrix I I ℂ) :
    choiMap J X = ∑ a, ∑ b, X a b • block J a b := rfl

/-- The actual finite ancillary amplification, assembled as operator blocks. -/
def amplification (R : Matrix I I ℂ →ₗ[ℂ] TC F) (X : Matrix (L × I) (L × I) ℂ) :
    TC (Blocks L F) := assemble (fun l m => R (fun a b => X (l, a) (m, b)))

omit [Fintype I] in
@[simp] theorem block_amplification (R : Matrix I I ℂ →ₗ[ℂ] TC F)
    (X : Matrix (L × I) (L × I) ℂ) (l m : L) :
    block (amplification R X) l m = R (fun a b => X (l,a) (m,b)) := block_assemble _ _ _

/-- Complete positivity on arbitrary finite ancillas, with an unrestricted
trace-class Hilbert-space output at every amplification. -/
def CompletelyPositive (R : Matrix I I ℂ →ₗ[ℂ] TC F) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (X : Matrix (L × I) (L × I) ℂ),
    X.PosSemidef → (amplification R X).val.IsPositive

def TracePreserving (R : Matrix I I ℂ →ₗ[ℂ] TC F) : Prop :=
  ∀ X, trace (R X) = X.trace

theorem choiMap_trace (J : TC (Blocks I F)) (X : Matrix I I ℂ) :
    trace (choiMap J X) = ∑ a, ∑ b, X a b * marginal J a b := by
  simp [choiMap_apply, map_sum, map_smul, marginal_apply]

theorem choiMap_tracePreserving [DecidableEq I] (J : TC (Blocks I F)) (hJ : marginal J = 1) :
    TracePreserving (choiMap J) := by
  intro X
  rw [choiMap_trace, hJ]
  simp [Matrix.one_apply, Matrix.trace]

/-- Exact positive-square-root factorization of every finite amplification.
Only X is a finite matrix; the positive Choi operator J need not have finite rank. -/
theorem amplification_choi_factorization [DecidableEq I] [DecidableEq L]
    (J : TC (Blocks I F)) (B : Matrix (L × I) (L × I) ℂ) :
    amplification (choiMap J) (B * Bᴴ) =
      ∑ t, localCross (fun l a => B (l,a) t) (fun l a => B (l,a) t) J := by
  apply block_ext
  intro l m
  rw [block_amplification, choiMap_apply]
  simp only [block_sum, block_localCross, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_smul, RCLike.star_def]
  calc
    _ = ∑ a, ∑ t, ∑ b, (B (l,a) t * conj (B (m,b) t)) • block J a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem choiMap_completelyPositive [DecidableEq I] (J : TC (Blocks I F)) (hJ : J.val.IsPositive) :
    CompletelyPositive (choiMap J) := by
  intro L _ _ X hX
  let B := CFC.sqrt X
  have hB : B * Bᴴ = X := by
    rw [(CFC.sqrt_nonneg X).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self X hX.nonneg
  rw [← hB, amplification_choi_factorization]
  simp only [Submodule.coe_sum]
  exact isPositive_sum (T := fun t : L × I =>
      (localCross (fun l a => B (l,a) t) (fun l a => B (l,a) t) J).val)
    Finset.univ (fun t _ => localCross_positive _ J hJ)

/-- Literal vectorization is sent to the C sandwich of the input-first Choi
operator. This identity holds for every C and every trace-class J. -/
theorem amplification_choi_vector (J : TC (Blocks I F)) (C : Matrix I I ℂ) :
    amplification (choiMap J) (fun ab cd : I × I => C ab.1 ab.2 * conj (C cd.1 cd.2)) =
      localCross C C J := by
  apply block_ext
  intro l m
  rw [block_amplification, choiMap_apply, block_localCross]

end CVQKD.TraceClass
