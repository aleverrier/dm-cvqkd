import CVQKD.TraceClass.Choi

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The ordinary finite-register tensor product, as actual operator blocks. -/
def tensorTC (Q : Matrix I I ℂ) (zeta : TC F) : TC (Blocks I F) :=
  assemble (fun a b => Q a b • zeta)

@[simp] theorem block_tensorTC (Q : Matrix I I ℂ) (zeta : TC F) (a b : I) :
    block (tensorTC Q zeta) a b = Q a b • zeta := block_assemble _ _ _

theorem marginal_tensorTC (Q : Matrix I I ℂ) (zeta : TC F) :
    marginal (tensorTC Q zeta) = trace zeta • Q := by
  ext a b
  simp [marginal_apply, block_tensorTC, map_smul, mul_comm]

theorem localCross_tensorTC (A B : Matrix L I ℂ) (Q : Matrix I I ℂ) (zeta : TC F) :
    localCross A B (tensorTC Q zeta) = tensorTC (A * Q * Bᴴ) zeta := by
  apply block_ext
  intro l m
  rw [block_localCross, block_tensorTC]
  simp only [block_tensorTC, smul_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.sum_smul, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ring

theorem tensorTC_one_positive [DecidableEq I] (zeta : TC F) (hz : zeta.val.IsPositive) :
    (tensorTC (1 : Matrix I I ℂ) zeta).val.IsPositive := by
  have he : tensorTC (1 : Matrix I I ℂ) zeta =
      ∑ i : I, crossMap (insert (F := F) i) (insert (F := F) i) zeta := by
    simp only [tensorTC, assemble, Matrix.one_apply, ite_smul, one_smul, zero_smul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg (Ne.symm hba), map_zero]
    · simp
  rw [he]
  simp only [Submodule.coe_sum, crossMap_val]
  exact isPositive_sum (T := fun i : I => insert (F := F) i ∘L zeta.val ∘L (insert (F := F) i).adjoint)
    Finset.univ (fun i _ => hz.conj_adjoint (insert (F := F) i))

theorem tensorTC_positive [DecidableEq I] (Q : Matrix I I ℂ) (hQ : Q.PosSemidef)
    (zeta : TC F) (hz : zeta.val.IsPositive) : (tensorTC Q zeta).val.IsPositive := by
  have hB : CFC.sqrt Q * 1 * (CFC.sqrt Q)ᴴ = Q := by
    rw [mul_one, (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  rw [← hB, ← localCross_tensorTC]
  exact localCross_positive _ _ (tensorTC_one_positive zeta hz)

@[simp] theorem tensorTC_zero (zeta : TC F) : tensorTC (0 : Matrix I I ℂ) zeta = 0 := by
  simp [tensorTC, assemble]

end CVQKD.TraceClass
