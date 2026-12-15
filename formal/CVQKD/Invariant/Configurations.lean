import CVQKD.Invariant.Complexification
import CVQKD.Invariant.PairAlgebra
import Mathlib.Algebra.MvPolynomial.Funext

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

abbrev Columns (n : ℕ) := Matrix (Fin n) (Fin 2) ℂ

def configuration (n : ℕ) (C D : Columns n) : PhysicalModes n → ℂ :=
  Sum.elim (fun ri => C ri.1 ri.2) (fun rj => D rj.1 rj.2)

def canonicalColumns (n : ℕ) : Columns n :=
  fun r i => if r.val = i.val then 1 else 0

theorem canonicalColumns_mul (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (r : Fin n) (j : Fin 2) :
    (canonicalColumns n * M) r j = if h : r.val < 2 then M ⟨r.val,h⟩ j else 0 := by
  by_cases hr : r.val < 2
  · simp only [Matrix.mul_apply, canonicalColumns, ite_mul, one_mul, zero_mul, dif_pos hr]
    rw [Finset.sum_eq_single (⟨r.val,hr⟩ : Fin 2)]
    · simp
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro h
      exact (hi (Fin.ext h.symm)).elim
    · simp
  · rw [dif_neg hr]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hri : r.val ≠ i.val := by omega
    simp [canonicalColumns, hri]

theorem eval_pairEmbedding (n : ℕ) (C D : Columns n) (p : MvPolynomial PairIndex ℂ) :
    eval (configuration n C D) (pairEmbedding n p) =
      eval (fun ij => (C.transpose * D) ij.1 ij.2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pairEmbedding]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp =>
    simp only [map_mul, hp]
    congr 1
    simp [pairEmbedding, pairPolynomial, configuration, Matrix.mul_apply,
      Matrix.transpose_apply]

theorem eval_pairRetraction (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    eval (fun ij => M ij.1 ij.2) (pairRetraction n p) =
      eval (configuration n (canonicalColumns n) (canonicalColumns n * M)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pairRetraction]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, hp]
    congr 1
    cases m with
    | inl ri => simp [pairRetraction, configuration, canonicalColumns, apply_ite]
    | inr rj => simp +contextual [pairRetraction, configuration, canonicalColumns_mul, apply_dite]

theorem eval_glSubstitution (n : ℕ) (g : GeneralLinearModes n) (C D : Columns n)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    eval (configuration n C D) (glSubstitution n g p) =
      eval (configuration n ((g : Matrix (Fin n) (Fin n) ℂ).transpose * C)
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * D)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [glSubstitution]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, hp]
    congr 1
    rcases m with ⟨r,i⟩ | ⟨r,i⟩ <;>
      simp [glSubstitution, linearSubstitution_X, bankMatrix, Matrix.kronecker,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply, ite_smul,
        configuration, Matrix.mul_apply, Matrix.transpose_apply]

def transposeUnit (n : ℕ) (g : GeneralLinearModes n) : GeneralLinearModes n where
  val := (g : Matrix (Fin n) (Fin n) ℂ).transpose
  inv := (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ).transpose
  val_inv := by simp [← Matrix.transpose_mul]
  inv_val := by simp [← Matrix.transpose_mul]

/-- A nonzero polynomial multiplier suffices for extension from its nonzero
locus. This proves polynomial identity without assuming topological density. -/
theorem polynomial_eq_of_nonzero_locus {ι : Type*} (p q f : MvPolynomial ι ℂ)
    (hf : f ≠ 0) (h : ∀ x : ι → ℂ, eval x f ≠ 0 → eval x p = eval x q) : p = q := by
  have hzero : (p - q) * f = 0 := by
    apply MvPolynomial.funext
    intro x
    by_cases hx : eval x f = 0
    · simp [hx]
    · simp [h x hx]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hf)

end CVQKD.Invariant
