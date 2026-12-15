import CVQKD.Heterodyne.Coherent
import CVQKD.VirtualSymmetry.Geometry
import CVQKD.Purification.ABAction

/-! Actual ordinary-coherent covariance for the physical passive action.
Both honest records transform by U because the second recorded amplitude is
complex conjugated before forming the optical ket. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open Matrix MvPolynomial
namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Invariant CVQKD.Purification CVQKD.VirtualSymmetry

variable {M : Type*} [Fintype M] [DecidableEq M]

private theorem inverse_transpose_conj (U : Matrix.unitaryGroup M ℂ) (α : Amplitudes M) :
    (U⁻¹ : Matrix.unitaryGroup M ℂ).val.transpose *ᵥ (fun i => conj (α i)) =
      fun i => conj (unitaryAmplitude M U α i) := by
  ext i
  simp only [unitaryAmplitude_apply, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    map_sum, map_mul, RCLike.star_def]

/-- The ordinary coherent ket transforms by the literal one-particle unitary. -/
theorem secondQuantization_opticalCoherent (U : Matrix.unitaryGroup M ℂ) (α : Amplitudes M) :
    secondQuantization U (opticalCoherent α) = opticalCoherent (unitaryAmplitude M U α) := by
  apply ext_inner_right ℂ
  intro v
  refine polynomialVector_denseRange.induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  have hu : secondQuantization U
      (secondQuantization U⁻¹ (polynomialVector p)) = polynomialVector p := by
    have h := congrArg (fun L : Space M →L[ℂ] Space M => L (polynomialVector p))
      (secondQuantization_mul U U⁻¹).symm
    simpa using h
  calc
    inner ℂ (secondQuantization U (opticalCoherent α)) (polynomialVector p) =
        inner ℂ (opticalCoherent α) (secondQuantization U⁻¹ (polynomialVector p)) := by
      conv_lhs => rw [← hu]
      exact secondQuantization_inner U _ _
    _ = inner ℂ (opticalCoherent (unitaryAmplitude M U α)) (polynomialVector p) := by
      rw [secondQuantization_polynomial, opticalCoherent_inner_polynomial,
        opticalCoherent_inner_polynomial, eval_linearSubstitution, inverse_transpose_conj,
        (unitaryAmplitude M U).norm_map]

/-- Optical AB amplitudes corresponding to the honest records X=x and Y=conj(beta). -/
def recordAmplitude (n : ℕ) (x y : Outcome n) : Amplitudes (ABModes n) :=
  WithLp.toLp 2 (fun ri => if ri.2 = 0 then x ri.1 else conj (y ri.1))

@[simp] theorem recordAmplitude_zero (n : ℕ) (x y : Outcome n) (r : Fin n) :
    recordAmplitude n x y (r, 0) = x r := by simp [recordAmplitude]

@[simp] theorem recordAmplitude_one (n : ℕ) (x y : Outcome n) (r : Fin n) :
    recordAmplitude n x y (r, 1) = conj (y r) := by simp [recordAmplitude]

theorem recordAmplitude_norm_sq (n : ℕ) (x y : Outcome n) :
    ‖recordAmplitude n x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two,
    recordAmplitude_zero, recordAmplitude_one, Complex.norm_conj, Finset.sum_add_distrib]

theorem unitaryAmplitude_recordAmplitude (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) :
    unitaryAmplitude (ABModes n) (abUnitary n U) (recordAmplitude n x y) =
      recordAmplitude n (outcomeAction n U x) (outcomeAction n U y) := by
  ext ⟨r,i⟩
  fin_cases i <;>
    simp [unitaryAmplitude_apply, abUnitary, abMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, recordAmplitude,
      outcomeAction_apply, map_sum, map_mul]

/-- Exact W_U covariance, retaining both recorded amplitudes and their conjugation convention. -/
theorem abAction_opticalCoherent (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) :
    abAction n U (opticalCoherent (recordAmplitude n x y)) =
      opticalCoherent (recordAmplitude n (outcomeAction n U x) (outcomeAction n U y)) := by
  change secondQuantization (abUnitary n U) _ = _
  rw [secondQuantization_opticalCoherent, unitaryAmplitude_recordAmplitude]

end CVQKD.Heterodyne
