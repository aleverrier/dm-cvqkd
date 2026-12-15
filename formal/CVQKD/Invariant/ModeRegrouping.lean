import CVQKD.Invariant.PhotonSectors
import Mathlib.Tactic.FinCases

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

/-- Target left bank is (A,B); target right bank is (A′,B′). Thus
c₁=A, c₂=B′, d₁=B, d₂=A′. This is a mode permutation, not a tensor assumption. -/
def regroupABCopy (n : ℕ) : PhysicalModes n ≃ (Fin n × Fin 2) ⊕ (Fin n × Fin 2) where
  toFun := Sum.elim
    (fun ri => if ri.2 = 0 then Sum.inl (ri.1,0) else Sum.inr (ri.1,1))
    (fun rj => if rj.2 = 0 then Sum.inl (rj.1,1) else Sum.inr (rj.1,0))
  invFun := Sum.elim
    (fun ri => if ri.2 = 0 then Sum.inl (ri.1,0) else Sum.inr (ri.1,0))
    (fun rj => if rj.2 = 0 then Sum.inr (rj.1,1) else Sum.inl (rj.1,1))
  left_inv := by
    rintro (⟨r,i⟩ | ⟨r,i⟩) <;> fin_cases i <;> rfl
  right_inv := by
    rintro (⟨r,i⟩ | ⟨r,i⟩) <;> fin_cases i <;> rfl

def abMatrix (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  fun si rj => if si.2 = rj.2 then (if rj.2 = 0 then U si.1 rj.1 else conj (U si.1 rj.1)) else 0

/-- The conjugate copy acts on (A′,B′) by (conjugate U,U). -/
theorem passiveMatrix_regroupABCopy (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    (passiveMatrix n U).submatrix (regroupABCopy n).symm (regroupABCopy n).symm =
      Matrix.fromBlocks (abMatrix n U) 0 0 ((abMatrix n U).map (starRingEnd ℂ)) := by
  ext si rj
  rcases si with ⟨s,i⟩ | ⟨s,i⟩ <;> rcases rj with ⟨r,j⟩ | ⟨r,j⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp [passiveMatrix, regroupABCopy, abMatrix, Matrix.kronecker]

variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

omit [DecidableEq M] [DecidableEq N] in
theorem rename_linearSubstitution (e : M ≃ N) (A : Matrix M M ℂ)
    (p : MvPolynomial M ℂ) :
    rename e (linearSubstitution A p) =
      linearSubstitution (A.submatrix e.symm e.symm) (rename e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, linearSubstitution_X, map_sum, map_smul, rename_X, hp]
    congr 1
    simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using
      (Equiv.sum_comp e (fun j => A (e.symm j) i • X j))

/-- Full Hilbert-space regrouping of the action, using the existing occupation isometry. -/
def regroupedPassiveEquiv (n : ℕ) (U : ModeUnitary n) :
    PhysicalSpace n ≃ₗᵢ[ℂ] PhysicalSpace n :=
  (modeRename (regroupABCopy n)).symm.trans
    ((passiveActionEquiv n U).trans (modeRename (regroupABCopy n)))

/-- The explicitly regrouped action has precisely W_U and its conjugate-copy
one-particle substitution on every finite polynomial, including non-pair states. -/
theorem regroupedPassive_polynomial (n : ℕ) (U : ModeUnitary n)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    modeRename (regroupABCopy n) (passiveAction n U (polynomialVector p)) =
      polynomialVector (linearSubstitution
        (Matrix.fromBlocks (abMatrix n U) 0 0 ((abMatrix n U).map (starRingEnd ℂ)))
        (rename (regroupABCopy n) p)) := by
  rw [passiveAction_polynomial, modeRename_polynomial, rename_linearSubstitution,
    passiveMatrix_regroupABCopy]

end CVQKD.Invariant
