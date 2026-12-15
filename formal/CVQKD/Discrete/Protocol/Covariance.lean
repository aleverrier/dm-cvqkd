import CVQKD.Discrete.Protocol.Transfer
import CVQKD.Components.RecordMoments
import CVQKD.Components.CovarianceAlgebra

open CVQKD.Fock CVQKD.Components CVQKD.Resolution
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate
namespace CVQKD.Discrete

/-- Select the first entry of each bank, in order (x,y). -/
def physical : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j => Sum.elim (fun k => !![1,0;0,0] k j)
                                  (fun k => !![0,1;0,0] k j) i)

/-- The upper off-diagonal entry represents E[x conj(y)] in the Gaussian application. -/
def compressed (x : ParameterMatrix) : M2 :=
  physicalᴴ * (mixed x x)⁻¹ * physical

theorem compressed_hermitian {x : ParameterMatrix} (hx : x ∈ matrixBall) :
    (compressed x).IsHermitian := by
  have he := ((mixed_positive_iff x).mpr hx).inv.isHermitian
  unfold compressed
  rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,he.eq,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

def cov (A B : ℝ) (z : ℂ) : M2 := !![↑A,conj z; z,↑B]

theorem compressed_shape {x : ParameterMatrix} (hx : x ∈ matrixBall) :
    compressed x = cov (compressed x 0 0).re (compressed x 1 1).re (compressed x 1 0) := by
  have h := compressed_hermitian hx
  have h0 := (Complex.conj_eq_iff_re.mp (h.apply 0 0)).symm
  have h1 := (Complex.conj_eq_iff_re.mp (h.apply 1 1)).symm
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact (h.apply 0 1).symm
  · rfl
  · exact h1

variable (T : OpticalTilt)

def OpticalTilt.shift : ℂ := ↑T.s * ↑T.a

def OpticalTilt.scoreForm : M2 := !![↑(T.s*T.h), -T.shift; -(T.s:ℂ)*T.a, ↑T.s]

theorem OpticalTilt.physical_update (X : M2) :
    tilted (1+T.s*T.h) (1+T.s) T.shift X X =
      mixed X X + physical * (T.scoreForm * physicalᴴ) := by
  have hupdate : physical * (T.scoreForm * physicalᴴ) =
      fromBlocks (corner ↑(T.s*T.h)) (-corner T.shift) (-(corner T.shift)ᴴ) (corner ↑T.s) := by
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [physical,OpticalTilt.scoreForm,corner,OpticalTilt.shift]
  rw [hupdate,mixed,fromBlocks_add,corner_bank,corner_bank]
  simp only [tilted,conjTranspose_add,neg_add]

theorem OpticalTilt.physical_polynomial (A B : ℝ) (z : ℂ) :
    (1+T.scoreForm * cov A B z).det.re =
      1+T.s*(B+T.h*A-2*T.a*z.re)+T.s^2*(T.h-T.a^2)*(A*B-‖z‖^2) := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply,Fin.sum_univ_two]
  simp [OpticalTilt.scoreForm,cov,OpticalTilt.shift,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem OpticalTilt.determinant_ratio {x : ParameterMatrix} (hx : x ∈ matrixBall) :
    (tilted (1+T.s*T.h) (1+T.s) T.shift x x).det.re =
      T.D x * normalizingDeterminant x := by
  rw [tilted_mixed_determinant T.hp T.hq T.J_relation, Complex.re_ofReal_mul,
      Matrix.det_one_sub_mul_comm,OpticalTilt.D,div_mul_cancel₀ _ (normalizingDeterminant_pos_of_mem hx).ne', normalizingDeterminant_eq_re_det]
  rfl

/-- The determinant in score_transfer is precisely the nonlinear covariance statistic.
Identifying the compression with measured moments is a separate optical statement. -/
theorem OpticalTilt.D_covariance {x : ParameterMatrix} (hx : x ∈ matrixBall) :
    T.D x = let A := (compressed x 0 0).re
            let B := (compressed x 1 1).re
            let z := compressed x 1 0
            1+T.s*(B+T.h*A-2*T.a*z.re)+T.s^2*(T.h-T.a^2)*(A*B-‖z‖^2) := by
  have hm := (mixed_positive_iff x).mpr hx
  have hdet := Complex.pos_iff.mp hm.det_pos
  have he := T.determinant_ratio hx
  rw [T.physical_update,Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr hm.det_pos.ne'),
    Complex.mul_re,← hdet.2,zero_mul,sub_zero] at he
  have hr : (mixed x x).det.re = normalizingDeterminant x := by
    rw [mixed,det_fromBlocks_one₂₂,neg_mul_neg,normalizingDeterminant_eq_re_det]
  rw [hr,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc physicalᴴ] at he
  have tmp : T.D x = (1+T.scoreForm * compressed x).det.re := by
    apply mul_right_cancel₀ (normalizingDeterminant_pos_of_mem hx).ne'
    exact he.symm.trans (mul_comm _ _)
  conv_lhs => rw [tmp,compressed_shape hx,T.physical_polynomial]

theorem mixed_inverse {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    (mixed X X)⁻¹ = fromBlocks (leftCovariance X) (crossCovariance X)
      (crossCovariance X)ᴴ (rightCovariance X) := by
  apply Matrix.inv_eq_right_inv
  have hc : (crossCovariance X)ᴴ = Xᴴ * leftCovariance X := by
    rw [crossCovariance,conjTranspose_mul,(leftCovariance_posDef X hX).isHermitian.eq]
  have hl : X * (crossCovariance X)ᴴ = leftCovariance X - 1 := by
    rw [crossCovariance_eq_mul_right X hX,conjTranspose_mul,
      (rightCovariance_posDef X hX).isHermitian.eq,← Matrix.mul_assoc,
      leftCovariance_sub_one X hX]
  have hr : Xᴴ * crossCovariance X = rightCovariance X - 1 := by
    rw [crossCovariance,← Matrix.mul_assoc,rightCovariance_sub_one X hX]
  rw [mixed,fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.neg_mul]
  rw [hl, hr, hc, crossCovariance_eq_mul_right X hX, ← sub_eq_add_neg,
    sub_sub_cancel, add_neg_cancel, neg_add_cancel, add_comm, ← sub_eq_add_neg,
    sub_sub_cancel, fromBlocks_one]

theorem compressed_record {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    compressed X = cov (aliceVariance X) (bobVariance X) (recordedCorrelation X) := by
  rw [compressed_shape hX]
  simp [compressed, mixed_inverse hX,physical,Matrix.mul_apply,Fintype.sum_sum_type,
    Fin.sum_univ_two,aliceVariance,bobVariance,recordedCorrelation]

/-- The measured covariance uses the recorded, conjugated Bob convention. -/
theorem OpticalTilt.D_record {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    T.D X = 1 + T.s * (bobVariance X + T.h * aliceVariance X -
        2*T.a*(recordedCorrelation X).re) +
      T.s^2 * (T.h - T.a^2) *
        (aliceVariance X * bobVariance X - ‖recordedCorrelation X‖^2) := by
  rw [T.D_covariance hX, compressed_record hX]
  simp [cov]

end CVQKD.Discrete
