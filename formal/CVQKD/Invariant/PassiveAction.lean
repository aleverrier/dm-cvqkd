import CVQKD.Invariant.SecondQuantization

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

@[simp] theorem passiveMatrix_one (n : ℕ) : passiveMatrix n 1 = 1 := by
  simp [passiveMatrix, Matrix.fromBlocks_one]

theorem passiveMatrix_mul (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    passiveMatrix n (A * B) = passiveMatrix n A * passiveMatrix n B := by
  simp only [passiveMatrix, Matrix.kronecker, Matrix.fromBlocks_multiply, zero_mul, mul_zero, zero_add,
    add_zero, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  rw [← RingHom.mapMatrix_apply, map_mul]
  rfl

theorem passiveMatrix_star (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    passiveMatrix n Aᴴ = (passiveMatrix n A)ᴴ := by
  simp only [passiveMatrix, Matrix.kronecker, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rfl

def passiveUnitary (n : ℕ) (U : ModeUnitary n) : Matrix.unitaryGroup (PhysicalModes n) ℂ :=
  ⟨passiveMatrix n U, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (passiveMatrix n U)ᴴ * passiveMatrix n U = 1
    have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1 := U.property.1
    rw [← passiveMatrix_star, ← passiveMatrix_mul, hU, passiveMatrix_one]⟩

theorem passiveAction_eq_secondQuantization (n : ℕ) (U : ModeUnitary n) :
    passiveAction n U = secondQuantization (passiveUnitary n U) := rfl

@[simp] theorem passiveAction_polynomial (n : ℕ) (U : ModeUnitary n)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    passiveAction n U (polynomialVector p) =
      polynomialVector (linearSubstitution (passiveMatrix n U) p) :=
  secondQuantization_polynomial (passiveUnitary n U) p

@[simp] theorem passiveAction_one (n : ℕ) :
    passiveAction n 1 = ContinuousLinearMap.id ℂ (PhysicalSpace n) := by
  rw [passiveAction_eq_secondQuantization]
  have h : passiveUnitary n 1 = 1 := Subtype.ext (passiveMatrix_one n)
  rw [h, secondQuantization_one]

theorem passiveAction_mul (n : ℕ) (U V : ModeUnitary n) :
    passiveAction n (U * V) = (passiveAction n U).comp (passiveAction n V) := by
  simp only [passiveAction_eq_secondQuantization]
  have h : passiveUnitary n (U * V) = passiveUnitary n U * passiveUnitary n V :=
    Subtype.ext (passiveMatrix_mul n U V)
  rw [h, secondQuantization_mul]

theorem passiveAction_inverse (n : ℕ) (U : ModeUnitary n) :
    (passiveAction n U⁻¹).comp (passiveAction n U) = ContinuousLinearMap.id ℂ _ ∧
    (passiveAction n U).comp (passiveAction n U⁻¹) = ContinuousLinearMap.id ℂ _ := by
  constructor <;> rw [← passiveAction_mul] <;> simp

theorem passiveAction_inner (n : ℕ) (U : ModeUnitary n) (x y : PhysicalSpace n) :
    inner ℂ (passiveAction n U x) (passiveAction n U y) = inner ℂ x y :=
  secondQuantization_inner (passiveUnitary n U) x y

/-- Surjective complex-linear isometry on the full physical Fock space. -/
def passiveActionEquiv (n : ℕ) (U : ModeUnitary n) :
    PhysicalSpace n ≃ₗᵢ[ℂ] PhysicalSpace n := secondQuantizationEquiv (passiveUnitary n U)

@[simp] theorem passiveAction_vacuum (n : ℕ) (U : ModeUnitary n) :
    passiveAction n U (occupationKet 0) = occupationKet 0 := by
  rw [← polynomialVector_one, passiveAction_polynomial, map_one]

@[simp] theorem passiveSubstitution_c (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n) (i : Fin 2) :
    linearSubstitution (passiveMatrix n U) (X (Sum.inl (r,i))) =
      ∑ s, U s r • X (Sum.inl (s,i)) := by
  simp [linearSubstitution_X, passiveMatrix, Matrix.kronecker,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply, ite_smul]

@[simp] theorem passiveSubstitution_d (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n) (j : Fin 2) :
    linearSubstitution (passiveMatrix n U) (X (Sum.inr (r,j))) =
      ∑ s, conj (U s r) • X (Sum.inr (s,j)) := by
  simp [linearSubstitution_X, passiveMatrix, Matrix.kronecker,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply, ite_smul]

theorem passiveSubstitution_pair (n : ℕ) (U : ModeUnitary n) (i j : Fin 2) :
    linearSubstitution (passiveMatrix n U) (pairPolynomial n i j) = pairPolynomial n i j := by
  have h (s t : Fin n) : ∑ r, U s r * conj (U t r) = if s = t then 1 else 0 := by
    have hU := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A s t) U.property.2
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, starRingEnd_apply] using hU
  simp only [pairPolynomial, map_sum, map_mul, passiveSubstitution_c, passiveSubstitution_d,
    Finset.sum_mul, Finset.mul_sum, smul_mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h, ite_smul, eq_comm]

@[simp] theorem mem_fixedSpace (n : ℕ) (x : PhysicalSpace n) :
    x ∈ fixedSpace n ↔ ∀ U : ModeUnitary n, passiveAction n U x = x := by
  simp [fixedSpace, sub_eq_zero]

theorem pairSector_le_fixedSpace (n k : ℕ) : pairSector n k ≤ fixedSpace n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m, _, rfl⟩
  change pairMonomial n m ∈ fixedSpace n
  rw [mem_fixedSpace]
  intro U
  simp only [pairMonomial, passiveAction_polynomial, map_prod, map_pow,
    passiveSubstitution_pair]

end CVQKD.Invariant
