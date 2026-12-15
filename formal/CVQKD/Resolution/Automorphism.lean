import CVQKD.Resolution.BallAlgebra

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace CVQKD.Resolution
open CVQKD.Fock

/-- The concrete matrix-ball fractional transformation. -/
def ballMap (A Z : ParameterMatrix) : ParameterMatrix :=
  A - leftRoot A * Z * (1 - A.conjTranspose * Z)⁻¹ * rightRoot A

theorem rightRoot_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    A.conjTranspose * leftRoot A = rightRoot A * A.conjTranspose := by
  have h := congrArg Matrix.conjTranspose (leftRoot_intertwining A hA)
  simpa only [conjTranspose_mul, (leftRoot_hermitian A).eq,
    (rightRoot_hermitian A).eq] using h

theorem leftRoot_inv_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (leftRoot A)⁻¹ * A = A * (rightRoot A)⁻¹ := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  apply (Matrix.inv_mul_eq_iff_eq_mul_of_invertible _ _ _).mpr
  rw [← mul_assoc, leftRoot_intertwining A hA, mul_assoc, Matrix.mul_inv_of_invertible,
    mul_one]

theorem rightRoot_inv_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    A.conjTranspose * (leftRoot A)⁻¹ = (rightRoot A)⁻¹ * A.conjTranspose := by
  have h := congrArg Matrix.conjTranspose (leftRoot_inv_intertwining A hA)
  simpa only [conjTranspose_mul, conjTranspose_nonsing_inv,
    (leftRoot_hermitian A).eq, (rightRoot_hermitian A).eq] using h

theorem ballMap_left_cleared (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    (1 - Z * A.conjTranspose) * (leftRoot A)⁻¹ * ballMap A Z =
      (A - Z) * (rightRoot A)⁻¹ := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  let := (mixed_isUnit A Z hA hZ).invertible
  have hZU : (1 - Z * A.conjTranspose) * Z = Z * (1 - A.conjTranspose * Z) := by
    noncomm_ring
  have hQ : rightRoot A = (1 - A.conjTranspose * A) * (rightRoot A)⁻¹ := by
    change rightRoot A = rightDefect A * (rightRoot A)⁻¹
    rw [← rightRoot_mul_self A hA]
    simp
  unfold ballMap
  simp only [mul_sub, mul_assoc, Matrix.inv_mul_cancel_left_of_invertible]
  rw [leftRoot_inv_intertwining A hA]
  rw [← mul_assoc (1 - Z * A.conjTranspose) Z, hZU]
  simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible]
  conv_lhs => rhs; rw [hQ]
  noncomm_ring

theorem ballMap_right_cleared (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    leftRoot A * ballMap A Z * (rightRoot A)⁻¹ * (1 - A.conjTranspose * Z) = A - Z := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  let := (mixed_isUnit A Z hA hZ).invertible
  let U := 1 - A.conjTranspose * Z
  have hP := leftRoot_mul_self A hA
  change leftRoot A * (A - leftRoot A * Z * U⁻¹ * rightRoot A) *
    (rightRoot A)⁻¹ * U = A - Z
  calc
    _ = (leftRoot A * A) * (rightRoot A)⁻¹ * U -
        (leftRoot A * leftRoot A) * Z * U⁻¹ * rightRoot A * (rightRoot A)⁻¹ * U := by
      noncomm_ring
    _ = A * U - leftDefect A * Z := by
      rw [leftRoot_intertwining A hA, hP]
      simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible,
        Matrix.inv_mul_of_invertible, mul_one]
    _ = _ := by dsimp [U, leftDefect]; noncomm_ring

theorem ballMap_fractional (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    ballMap A Z = (leftRoot A)⁻¹ * (A - Z) * (1 - A.conjTranspose * Z)⁻¹ * rightRoot A := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  let := (mixed_isUnit A Z hA hZ).invertible
  have h := ballMap_right_cleared A Z hA hZ
  have h' := congrArg (fun W => (leftRoot A)⁻¹ * W *
    (1 - A.conjTranspose * Z)⁻¹ * rightRoot A) h
  simpa only [mul_assoc, Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
    Matrix.inv_mul_cancel_left_of_invertible, mul_one, one_mul] using h'

theorem ballMap_denominator (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    1 - A.conjTranspose * ballMap A Z =
      rightRoot A * (1 - A.conjTranspose * Z)⁻¹ * rightRoot A := by
  let := (mixed_isUnit A Z hA hZ).invertible
  have hQ := rightRoot_mul_self A hA
  have hI : 1 + A.conjTranspose * Z * (1 - A.conjTranspose * Z)⁻¹ =
      (1 - A.conjTranspose * Z)⁻¹ := by
    have h := Matrix.mul_inv_of_invertible (1 - A.conjTranspose * Z)
    simp only [sub_mul, one_mul] at h
    exact (eq_add_of_sub_eq h).symm
  unfold ballMap
  rw [mul_sub]
  simp only [← mul_assoc]
  rw [rightRoot_intertwining A hA]
  calc
    _ = (1 - A.conjTranspose * A) +
        rightRoot A * (A.conjTranspose * Z * (1 - A.conjTranspose * Z)⁻¹) * rightRoot A := by
      noncomm_ring
    _ = rightRoot A * (1 + A.conjTranspose * Z * (1 - A.conjTranspose * Z)⁻¹) * rightRoot A := by
      rw [mul_add, mul_one, add_mul, hQ]
      rfl
    _ = _ := by rw [hI]

theorem inverse_intertwining (X Y T : ParameterMatrix)
    (hX : IsUnit X) (hY : IsUnit Y) (h : X * T = T * Y) :
    X⁻¹ * T = T * Y⁻¹ := by
  let := hX.invertible
  let := hY.invertible
  apply (Matrix.inv_mul_eq_iff_eq_mul_of_invertible _ _ _).mpr
  rw [← mul_assoc, h, mul_assoc, Matrix.mul_inv_of_invertible, mul_one]

theorem leftDefect_inv_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (leftDefect A)⁻¹ * A = A * (rightDefect A)⁻¹ := by
  apply inverse_intertwining _ _ _ hA.isUnit
  · have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
    simpa [matrixBall, rightDefect] using h.isUnit
  · dsimp [leftDefect, rightDefect]
    noncomm_ring

theorem leftDefect_inv_woodbury (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (leftDefect A)⁻¹ = 1 + A * (rightDefect A)⁻¹ * A.conjTranspose := by
  let : Invertible (leftDefect A) := hA.isUnit.invertible
  have hY : IsUnit (rightDefect A) := by
    have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
    simpa [matrixBall, rightDefect] using h.isUnit
  let := hY.invertible
  have hXY : leftDefect A * A = A * rightDefect A := by
    dsimp [leftDefect, rightDefect]
    noncomm_ring
  apply Matrix.mul_right_injective_of_invertible (leftDefect A)
  dsimp only
  rw [Matrix.mul_inv_of_invertible, mul_add, mul_one,
    ← mul_assoc (leftDefect A), ← mul_assoc (leftDefect A), hXY]
  simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible]
  dsimp [leftDefect]
  noncomm_ring

theorem rightDefect_inv_woodbury (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (rightDefect A)⁻¹ = 1 + A.conjTranspose * (leftDefect A)⁻¹ * A := by
  have h := leftDefect_inv_woodbury A.conjTranspose ((conjTranspose_mem_matrixBall_iff A).mpr hA)
  simpa only [leftDefect, rightDefect, conjTranspose_conjTranspose] using h

theorem defect_inverse_identity (A Z W : ParameterMatrix) (hA : A ∈ matrixBall) :
    (1 - Z * A.conjTranspose) * (leftDefect A)⁻¹ * (1 - A * W.conjTranspose) -
      (A - Z) * (rightDefect A)⁻¹ * (A.conjTranspose - W.conjTranspose) =
      1 - Z * W.conjTranspose := by
  have hXA := leftDefect_inv_intertwining A hA
  have hAX : A.conjTranspose * (leftDefect A)⁻¹ = (rightDefect A)⁻¹ * A.conjTranspose := by
    have h := congrArg Matrix.conjTranspose hXA
    have hX : (leftDefect A).IsHermitian := hA.isHermitian
    have hY : (rightDefect A).IsHermitian := Matrix.isHermitian_one.sub
      (Matrix.isHermitian_conjTranspose_mul_self A)
    simpa only [conjTranspose_mul, conjTranspose_nonsing_inv, hX.eq, hY.eq] using h
  have hX := leftDefect_inv_woodbury A hA
  have hY := rightDefect_inv_woodbury A hA
  have hAYA : A * (rightDefect A)⁻¹ * A.conjTranspose = (leftDefect A)⁻¹ - 1 := by
    rw [hX]
    abel
  have hAXA : A.conjTranspose * (leftDefect A)⁻¹ * A = (rightDefect A)⁻¹ - 1 := by
    rw [hY]
    abel
  calc
    _ = (leftDefect A)⁻¹ - ((leftDefect A)⁻¹ * A) * W.conjTranspose -
        Z * (A.conjTranspose * (leftDefect A)⁻¹) +
        Z * (A.conjTranspose * (leftDefect A)⁻¹ * A) * W.conjTranspose -
        (A * (rightDefect A)⁻¹ * A.conjTranspose -
          (A * (rightDefect A)⁻¹) * W.conjTranspose -
          Z * ((rightDefect A)⁻¹ * A.conjTranspose) +
          Z * (rightDefect A)⁻¹ * W.conjTranspose) := by noncomm_ring
    _ = _ := by rw [hAXA, hAYA, hXA, hAX]; noncomm_ring

theorem one_sub_mul_conjTranspose_isUnit (Z A : ParameterMatrix)
    (hZ : Z ∈ matrixBall) (hA : A ∈ matrixBall) : IsUnit (1 - Z * A.conjTranspose) := by
  have h := mixed_isUnit Z.conjTranspose A.conjTranspose
    ((conjTranspose_mem_matrixBall_iff Z).mpr hZ)
    ((conjTranspose_mem_matrixBall_iff A).mpr hA)
  simpa only [conjTranspose_conjTranspose] using h

theorem ballMap_defect_cleared (A Z W : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) (hW : W ∈ matrixBall) :
    ((1 - Z * A.conjTranspose) * (leftRoot A)⁻¹) *
      (1 - ballMap A Z * (ballMap A W).conjTranspose) *
      ((leftRoot A)⁻¹ * (1 - A * W.conjTranspose)) = 1 - Z * W.conjTranspose := by
  have hP : (leftRoot A)⁻¹ * (leftRoot A)⁻¹ = (leftDefect A)⁻¹ := by
    rw [← Matrix.mul_inv_rev, leftRoot_mul_self A hA]
  have hQ : (rightRoot A)⁻¹ * (rightRoot A)⁻¹ = (rightDefect A)⁻¹ := by
    rw [← Matrix.mul_inv_rev, rightRoot_mul_self A hA]
  have hZ' := ballMap_left_cleared A Z hA hZ
  have hW' : (ballMap A W).conjTranspose * ((leftRoot A)⁻¹ * (1 - A * W.conjTranspose)) =
      (rightRoot A)⁻¹ * (A.conjTranspose - W.conjTranspose) := by
    have h := congrArg Matrix.conjTranspose (ballMap_left_cleared A W hA hW)
    simpa only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
      (leftRoot_hermitian A).eq, (rightRoot_hermitian A).eq] using h
  calc
    _ = (1 - Z * A.conjTranspose) * ((leftRoot A)⁻¹ * (leftRoot A)⁻¹) *
        (1 - A * W.conjTranspose) -
        (((1 - Z * A.conjTranspose) * (leftRoot A)⁻¹) * ballMap A Z) *
        ((ballMap A W).conjTranspose * ((leftRoot A)⁻¹ * (1 - A * W.conjTranspose))) := by
      noncomm_ring
    _ = (1 - Z * A.conjTranspose) * (leftDefect A)⁻¹ * (1 - A * W.conjTranspose) -
        (A - Z) * ((rightRoot A)⁻¹ * (rightRoot A)⁻¹) *
          (A.conjTranspose - W.conjTranspose) := by
      rw [hP, hZ', hW']
      simp only [mul_assoc]
    _ = _ := by rw [hQ]; exact defect_inverse_identity A Z W hA

/-- Exact two-point defect formula for the concrete fractional map. -/
theorem ballMap_defect (A Z W : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) (hW : W ∈ matrixBall) :
    1 - ballMap A Z * (ballMap A W).conjTranspose =
      leftRoot A * (1 - Z * A.conjTranspose)⁻¹ * (1 - Z * W.conjTranspose) *
        (1 - A * W.conjTranspose)⁻¹ * leftRoot A := by
  let := (leftRoot_isUnit A hA).invertible
  let := (one_sub_mul_conjTranspose_isUnit Z A hZ hA).invertible
  let := (one_sub_mul_conjTranspose_isUnit A W hA hW).invertible
  have h := ballMap_defect_cleared A Z W hA hZ hW
  have h' := congrArg (fun T => leftRoot A * (1 - Z * A.conjTranspose)⁻¹ * T *
    (1 - A * W.conjTranspose)⁻¹ * leftRoot A) h
  simpa only [mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
    Matrix.mul_inv_cancel_left_of_invertible, Matrix.mul_inv_of_invertible,
    Matrix.inv_mul_of_invertible, one_mul, mul_one] using h'

theorem ballMap_mem_matrixBall (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) : ballMap A Z ∈ matrixBall := by
  change (1 - ballMap A Z * (ballMap A Z).conjTranspose).PosDef
  rw [ballMap_defect A Z Z hA hZ hZ]
  have hL : IsUnit (leftRoot A * (1 - Z * A.conjTranspose)⁻¹) :=
    (leftRoot_isUnit A hA).mul ((Matrix.isUnit_nonsing_inv_iff).mpr
      (one_sub_mul_conjTranspose_isUnit Z A hZ hA))
  convert hL.posDef_star_right_conjugate_iff.mpr hZ using 1
  simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv,
    conjTranspose_sub, conjTranspose_one, conjTranspose_conjTranspose,
    (leftRoot_hermitian A).eq, mul_assoc]

theorem ballMap_denominator_inv (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    (1 - A.conjTranspose * ballMap A Z)⁻¹ =
      (rightRoot A)⁻¹ * (1 - A.conjTranspose * Z) * (rightRoot A)⁻¹ := by
  let := (mixed_isUnit A Z hA hZ).invertible
  rw [ballMap_denominator A Z hA hZ, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_inv_of_invertible]
  simp only [mul_assoc]

theorem ballMap_involution (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) : ballMap A (ballMap A Z) = Z := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  let := (mixed_isUnit A Z hA hZ).invertible
  rw [ballMap_fractional A (ballMap A Z) hA (ballMap_mem_matrixBall A Z hA hZ),
    ballMap_denominator_inv A Z hA hZ]
  conv_lhs => arg 1; arg 1; arg 2; unfold ballMap
  simp only [sub_sub_cancel, mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
    Matrix.mul_inv_cancel_left_of_invertible, Matrix.inv_mul_of_invertible,
    mul_one]

@[simp] theorem ballMap_zero (A : ParameterMatrix) : ballMap A 0 = A := by
  simp [ballMap]

theorem ballMap_self (A : ParameterMatrix) (hA : A ∈ matrixBall) : ballMap A A = 0 := by
  rw [ballMap_fractional A A hA hA]
  simp

theorem ballMap_injOn (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    Set.InjOn (ballMap A) matrixBall := by
  intro Z hZ W hW he
  have h := congrArg (ballMap A) he
  rwa [ballMap_involution A Z hA hZ, ballMap_involution A W hA hW] at h

theorem ballMap_image (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    ballMap A '' matrixBall = matrixBall := by
  apply Set.Subset.antisymm
  · rintro _ ⟨Z, hZ, rfl⟩
    exact ballMap_mem_matrixBall A Z hA hZ
  · intro Z hZ
    exact ⟨ballMap A Z, ballMap_mem_matrixBall A Z hA hZ, ballMap_involution A Z hA hZ⟩

end CVQKD.Resolution
