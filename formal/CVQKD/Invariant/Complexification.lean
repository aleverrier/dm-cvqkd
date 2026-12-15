import CVQKD.Invariant.DiagonalWeights
import CVQKD.Invariant.UnitaryDiagonalFactorization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

/-- Separate ket matrices for the two physical banks. -/
def bankMatrix (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (PhysicalModes n) (PhysicalModes n) ℂ :=
  Matrix.fromBlocks (Matrix.kronecker A (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
    (Matrix.kronecker B (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem bankMatrix_mul (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    bankMatrix n (A * C) (B * D) = bankMatrix n A B * bankMatrix n C D := by
  simp only [bankMatrix, Matrix.kronecker, Matrix.fromBlocks_multiply, zero_mul,
    mul_zero, zero_add, add_zero, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

abbrev GeneralLinearModes (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ

/-- The complexified ket action: g on c and inverse transpose on d. -/
def glSubstitution (n : ℕ) (g : GeneralLinearModes n) :
    MvPolynomial (PhysicalModes n) ℂ →ₐ[ℂ] MvPolynomial (PhysicalModes n) ℂ :=
  linearSubstitution (bankMatrix n g (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ).transpose)

theorem glSubstitution_mul (n : ℕ) (g h : GeneralLinearModes n) :
    glSubstitution n (g * h) = (glSubstitution n g).comp (glSubstitution n h) := by
  simp only [glSubstitution, _root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul,
    bankMatrix_mul, linearSubstitution_mul]

theorem glSubstitution_unitary (n : ℕ) (U : ModeUnitary n) :
    glSubstitution n (Unitary.toUnits U) = linearSubstitution (passiveMatrix n U) := rfl

def diagonalUnit (n : ℕ) (z : Fin n → ℂ) (hz : ∀ r, z r ≠ 0) : GeneralLinearModes n where
  val := Matrix.diagonal z
  inv := Matrix.diagonal (fun r => (z r)⁻¹)
  val_inv := by simp [Matrix.diagonal_mul_diagonal, hz]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, hz]

theorem glSubstitution_diagonal (n : ℕ) (z : Fin n → ℂ) (hz : ∀ r, z r ≠ 0) :
    glSubstitution n (diagonalUnit n z hz) =
      variableScaling (Sum.elim (fun ri => z ri.1) (fun rj => (z rj.1)⁻¹)) := by
  ext m : 1
  rcases m with ⟨r,i⟩ | ⟨r,i⟩ <;>
    simp [glSubstitution, diagonalUnit, bankMatrix, linearSubstitution_X,
      variableScaling, Matrix.kronecker, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.one_apply, Matrix.diagonal_apply, ite_smul]

/-- The polynomial U(n) invariance extends to GL(n,C) with the inverse dual
bank. Diagonal balance and the proved unitary-diagonal factorization discharge
all complexification premises. No Lie algebra or connectedness assumption. -/
theorem fixed_polynomial_GL (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p)
    (g : GeneralLinearModes n) : glSubstitution n g p = p := by
  obtain ⟨U, V, s, hs, hA⟩ := unitary_diagonal_factorization (g : Matrix (Fin n) (Fin n) ℂ) g.isUnit
  have hz (i : Fin n) : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs i).ne'
  let D := diagonalUnit n (fun i => (s i : ℂ)) hz
  have hfactor : g = Unitary.toUnits U * D * Unitary.toUnits V := Units.ext hA
  rw [hfactor, glSubstitution_mul, glSubstitution_mul, AlgHom.comp_apply, AlgHom.comp_apply]
  simp only [glSubstitution_unitary, hp]
  have hD : glSubstitution n D p = p := by
    exact (AlgHom.congr_fun (glSubstitution_diagonal n (fun i => (s i : ℂ)) hz) p).trans
      (fixed_polynomial_complex_diagonal n p hp (fun i => (s i : ℂ)) hz)
  rw [hD, hp]

end CVQKD.Invariant
