import CVQKD.Resolution.Automorphism
import CVQKD.Resolution.MatrixJacobian
import CVQKD.Resolution.WeightedMeasure
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
namespace CVQKD.Resolution
open CVQKD.Fock

theorem hasFDerivAt_matrix_inverse (X : ParameterMatrix) (hX : IsUnit X) :
    HasFDerivAt (fun Y : ParameterMatrix => Y⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℂ ParameterMatrix X⁻¹ X⁻¹) X := by
  obtain ⟨u, rfl⟩ := hX
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using
    (hasFDerivAt_ringInverse (𝕜 := ℂ) u)

theorem mixed_resolvent_identity (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    1 + Z * (1 - A.conjTranspose * Z)⁻¹ * A.conjTranspose =
      (1 - Z * A.conjTranspose)⁻¹ := by
  let := (mixed_isUnit A Z hA hZ).invertible
  let := (one_sub_mul_conjTranspose_isUnit Z A hZ hA).invertible
  have h := inverse_intertwining (1 - Z * A.conjTranspose) (1 - A.conjTranspose * Z) Z
    (one_sub_mul_conjTranspose_isUnit Z A hZ hA) (mixed_isUnit A Z hA hZ)
    (by noncomm_ring)
  rw [← h]
  have hi := Matrix.inv_mul_of_invertible (1 - Z * A.conjTranspose)
  rw [mul_sub, mul_one, ← mul_assoc] at hi
  exact (eq_add_of_sub_eq hi).symm

def ballMapDeriv (A Z : ParameterMatrix) : ParameterMatrix →L[ℂ] ParameterMatrix :=
  -ContinuousLinearMap.mulLeftRight ℂ ParameterMatrix
    (leftRoot A * (1 - Z * A.conjTranspose)⁻¹)
    ((1 - A.conjTranspose * Z)⁻¹ * rightRoot A)

theorem hasFDerivAt_ballMap (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    HasFDerivAt (ballMap A) (ballMapDeriv A Z) Z := by
  have hU := ((hasFDerivAt_id (𝕜 := ℂ) Z).const_mul A.conjTranspose).const_sub 1
  have hi := (hasFDerivAt_matrix_inverse (1 - A.conjTranspose * Z)
    (mixed_isUnit A Z hA hZ)).comp Z hU
  have hp := ((((hasFDerivAt_id (𝕜 := ℂ) Z).const_mul (leftRoot A)).mul' hi).mul_const'
    (rightRoot A)).const_sub A
  convert! hp using 1
  ext H : 1
  simp only [ballMapDeriv, _root_.neg_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.mulLeftRight_apply, Function.comp_apply, id_eq,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    neg_mul, mul_neg, neg_neg]
  have h := mixed_resolvent_identity A Z hA hZ
  rw [← h]
  noncomm_ring

theorem differentiableOn_ballMap (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    DifferentiableOn ℂ (ballMap A) matrixBall :=
  fun Z hZ => (hasFDerivAt_ballMap A Z hA hZ).differentiableAt.differentiableWithinAt

theorem normalizingDeterminant_ballMap (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    normalizingDeterminant (ballMap A Z) = normalizingDeterminant A * normalizingDeterminant Z /
      ‖(1 - A.conjTranspose * Z).det‖ ^ 2 := by
  have h := congrArg Matrix.det (ballMap_defect A Z Z hA hZ hZ)
  have hP : (leftRoot A).det * (leftRoot A).det = (normalizingDeterminant A : ℂ) := by
    rw [← Matrix.det_mul, leftRoot_mul_self A hA]
    exact det_one_sub_self_mul_conjTranspose A
  have hV : (1 - Z * A.conjTranspose).det = (1 - A.conjTranspose * Z).det :=
    Matrix.det_one_sub_mul_comm Z A.conjTranspose
  have hW : (1 - A * Z.conjTranspose).det = star ((1 - A.conjTranspose * Z).det) := by
    rw [← Matrix.det_conjTranspose]
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
    exact Matrix.det_one_sub_mul_comm A Z.conjTranspose
  simp only [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    hV, hW, det_one_sub_self_mul_conjTranspose] at h
  change (normalizingDeterminant (ballMap A Z) : ℂ) =
    (leftRoot A).det * (1 - A.conjTranspose * Z).det⁻¹ *
      (normalizingDeterminant Z : ℂ) * (star (1 - A.conjTranspose * Z).det)⁻¹ *
        (leftRoot A).det at h
  have hnorm : (‖(1 - A.conjTranspose * Z).det‖ ^ 2 : ℝ) =
      Complex.normSq ((1 - A.conjTranspose * Z).det) :=
    (Complex.normSq_eq_norm_sq _).symm
  apply Complex.ofReal_injective
  rw [hnorm]
  push_cast
  rw [← Complex.mul_conj]
  rw [h]
  rw [← hP]
  simp only [div_eq_mul_inv, starRingEnd_apply, _root_.mul_inv_rev]
  ring

theorem norm_det_leftRoot_sq (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    ‖(leftRoot A).det‖ ^ 2 = normalizingDeterminant A := by
  have h := congrArg (fun T : ParameterMatrix => ‖T.det‖) (leftRoot_mul_self A hA)
  rw [Matrix.det_mul, norm_mul] at h
  change ‖(leftRoot A).det‖ * ‖(leftRoot A).det‖ =
    ‖(1 - A * A.conjTranspose).det‖ at h
  rw [det_one_sub_self_mul_conjTranspose] at h
  change ‖(leftRoot A).det‖ * ‖(leftRoot A).det‖ = ‖(normalizingDeterminant A : ℂ)‖ at h
  simpa only [pow_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (normalizingDeterminant_pos_of_mem hA)] using h

theorem norm_det_rightRoot_sq (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    ‖(rightRoot A).det‖ ^ 2 = normalizingDeterminant A := by
  have h := norm_det_leftRoot_sq A.conjTranspose ((conjTranspose_mem_matrixBall_iff A).mpr hA)
  simpa only [leftRoot, rightRoot, leftDefect, rightDefect, conjTranspose_conjTranspose,
    normalizingDeterminant_conjTranspose] using h

theorem ballMapDeriv_eq_sandwich (A Z : ParameterMatrix) :
    ballMapDeriv A Z = matrixSandwichCLM
      (-(leftRoot A * (1 - Z * A.conjTranspose)⁻¹))
      ((1 - A.conjTranspose * Z)⁻¹ * rightRoot A) := by
  ext H : 1
  simp [ballMapDeriv, neg_mul]

/-- The real Jacobian is computed from the actual complex derivative by
restriction of scalars, using ordinary entry volume. -/
theorem abs_det_ballMapDeriv_real (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (_hZ : Z ∈ matrixBall) :
    |((ballMapDeriv A Z).restrictScalars ℝ).det| =
      normalizingDeterminant A ^ 4 / ‖(1 - A.conjTranspose * Z).det‖ ^ 8 := by
  rw [ballMapDeriv_eq_sandwich, abs_det_matrixSandwichCLM_real]
  have hd : (1 - Z * A.conjTranspose).det = (1 - A.conjTranspose * Z).det :=
    Matrix.det_one_sub_mul_comm Z A.conjTranspose
  simp only [Matrix.det_neg, Fintype.card_fin, even_two, Even.neg_pow,
    Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, norm_mul, norm_inv,
    one_pow, one_mul, hd]
  have hP := norm_det_leftRoot_sq A hA
  have hQ := norm_det_rightRoot_sq A hA
  calc
    _ = (‖(leftRoot A).det‖ ^ 2)^2 * (‖(rightRoot A).det‖ ^ 2)^2 /
        ‖(1 - A.conjTranspose * Z).det‖ ^ 8 := by
      simp only [div_eq_mul_inv, inv_pow, mul_pow]
      ring
    _ = _ := by rw [hP, hQ]; ring

/-- The exact holomorphic multiplier of the fractional transformation. -/
def ballMultiplier (n : ℕ) (A Z : ParameterMatrix) : ℂ :=
  ((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) *
    (1 - A.conjTranspose * Z).det⁻¹ ^ n

theorem norm_ballMultiplier_sq (n : ℕ) (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) :
    ‖ballMultiplier n A Z‖ ^ 2 = normalizingDeterminant A ^ n /
      (‖(1 - A.conjTranspose * Z).det‖ ^ 2) ^ n := by
  simp only [ballMultiplier, norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_inv, mul_pow, ← pow_mul]
  rw [Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (normalizingDeterminant_pos_of_mem hA).le]
  simp only [div_eq_mul_inv, inv_pow, pow_mul]

theorem weightedDensity_ballMap_jacobian (n : ℕ) (hn : 4 ≤ n)
    (A Z : ParameterMatrix) (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    weightedDensity n (ballMap A Z) * |((ballMapDeriv A Z).restrictScalars ℝ).det| =
      weightedDensity n Z * ‖ballMultiplier n A Z‖ ^ 2 := by
  rw [weightedDensity, normalizingDeterminant_ballMap A Z hA hZ,
    abs_det_ballMapDeriv_real A Z hA hZ, norm_ballMultiplier_sq n A Z hA, weightedDensity]
  have hpow : normalizingDeterminant A ^ n =
      normalizingDeterminant A ^ (n - 4) * normalizingDeterminant A ^ 4 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hnorm : (‖(1 - A.conjTranspose * Z).det‖ ^ 2) ^ n =
      (‖(1 - A.conjTranspose * Z).det‖ ^ 2) ^ (n - 4) *
        ‖(1 - A.conjTranspose * Z).det‖ ^ 8 := by
    rw [← show (‖(1 - A.conjTranspose * Z).det‖ ^ 2) ^ 4 =
        ‖(1 - A.conjTranspose * Z).det‖ ^ 8 by ring,
      ← pow_add, Nat.sub_add_cancel hn]
  rw [hpow, hnorm]
  simp only [mul_pow, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem det_ballMap_denominator (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    (1 - A.conjTranspose * ballMap A Z).det =
      (normalizingDeterminant A : ℂ) * (1 - A.conjTranspose * Z).det⁻¹ := by
  rw [ballMap_denominator A Z hA hZ, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hQ : (rightRoot A).det * (rightRoot A).det = (normalizingDeterminant A : ℂ) := by
    rw [← Matrix.det_mul, rightRoot_mul_self A hA]
    dsimp [rightDefect]
    rw [Matrix.det_one_sub_mul_comm]
    exact det_one_sub_self_mul_conjTranspose A
  rw [← hQ]
  ring

theorem ballMultiplier_cocycle (n : ℕ) (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    ballMultiplier n A (ballMap A Z) * ballMultiplier n A Z = 1 := by
  have hD : (normalizingDeterminant A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (normalizingDeterminant_pos_of_mem hA).ne'
  have hdet := mixed_det_ne_zero A Z hA hZ
  have hC : (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ) ^ 2 =
      (normalizingDeterminant A : ℂ)^n := by
    rw [← Complex.ofReal_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul,
      Real.sq_sqrt (normalizingDeterminant_pos_of_mem hA).le, Complex.ofReal_pow]
  unfold ballMultiplier
  rw [det_ballMap_denominator A Z hA hZ]
  calc
    _ = (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ)^2 *
        ((normalizingDeterminant A : ℂ) * (1 - A.conjTranspose * Z).det⁻¹)⁻¹ ^ n *
        (1 - A.conjTranspose * Z).det⁻¹ ^ n := by ring
    _ = _ := by
      rw [hC]
      simp only [mul_pow, _root_.mul_inv_rev, inv_inv, inv_pow]
      field_simp [hD, hdet]

end CVQKD.Resolution
