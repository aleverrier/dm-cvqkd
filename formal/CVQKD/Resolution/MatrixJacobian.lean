import CVQKD.Resolution.Measure
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix MeasureTheory
open scoped Kronecker CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Resolution
open CVQKD.Fock

/-- Ordinary nested-Pi entry volume is additive Haar measure. -/
scoped instance parameterMatrixIsAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure ParameterMatrix) :=
  Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Fin 2 → ℂ)))

/-- The actual matrix left/right multiplication as a complex linear map. -/
def matrixSandwich (L R : ParameterMatrix) : ParameterMatrix →ₗ[ℂ] ParameterMatrix :=
  (mulRightLinearMap (Fin 2) ℂ R).comp (mulLeftLinearMap (Fin 2) ℂ L)

@[simp] theorem matrixSandwich_apply (L R H : ParameterMatrix) :
    matrixSandwich L R H = L * H * R := rfl

/-- Column-stacking of the actual matrix entries, with the standard vec convention. -/
def matrixVecEquiv : ParameterMatrix ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun := Matrix.vec
  invFun f i j := f (j, i)
  left_inv _ := rfl
  right_inv f := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem matrixVecEquiv_apply (H : ParameterMatrix) :
    matrixVecEquiv H = Matrix.vec H := rfl

/-- The exact Kronecker coordinate matrix of H ↦ LHR; R is transposed, not adjointed. -/
theorem matrixSandwich_vec (L R : ParameterMatrix) :
    matrixVecEquiv.toLinearMap ∘ₗ matrixSandwich L R ∘ₗ matrixVecEquiv.symm.toLinearMap =
      Matrix.toLin' (Rᵀ ⊗ₖ L) := by
  apply LinearMap.ext
  intro v
  have h := Matrix.kronecker_mulVec_vec L (matrixVecEquiv.symm v) Rᵀ
  simpa only [Matrix.transpose_transpose, LinearMap.comp_apply,
    LinearEquiv.coe_coe, matrixSandwich_apply, matrixVecEquiv_apply,
    Matrix.toLin'_apply, ← matrixVecEquiv_apply, LinearEquiv.apply_symm_apply] using h.symm

/-- Literal complex determinant, valid even for singular left/right factors. -/
theorem det_matrixSandwich (L R : ParameterMatrix) :
    (matrixSandwich L R).det = L.det^2 * R.det^2 := by
  rw [← LinearMap.det_conj (matrixSandwich L R) matrixVecEquiv,
    matrixSandwich_vec, LinearMap.det_toLin', Matrix.det_kronecker, Matrix.det_transpose]
  simp [mul_comm]

/-- Complex-to-real determinant conversion uses the actual restriction of scalars. -/
theorem det_matrixSandwich_real (L R : ParameterMatrix) :
    ((matrixSandwich L R).restrictScalars ℝ).det =
      Complex.normSq (L.det^2 * R.det^2) := by
  rw [LinearMap.det_restrictScalars, det_matrixSandwich, Algebra.norm_complex_eq]
  rfl

/-- Exact real absolute Jacobian in ordinary entry coordinates. -/
theorem abs_det_matrixSandwich_real (L R : ParameterMatrix) :
    |((matrixSandwich L R).restrictScalars ℝ).det| = ‖L.det‖^4 * ‖R.det‖^4 := by
  rw [det_matrixSandwich_real, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, norm_mul, norm_pow, norm_pow]
  ring

/-- Finite-dimensional continuity of the actual sandwich map, with the existing
entrywise topology used by the ordinary nested-Pi matrix volume. -/
def matrixSandwichCLM (L R : ParameterMatrix) : ParameterMatrix →L[ℂ] ParameterMatrix :=
  (matrixSandwich L R).toContinuousLinearMap

@[simp] theorem matrixSandwichCLM_apply (L R H : ParameterMatrix) :
    matrixSandwichCLM L R H = L * H * R := rfl

theorem hasFDerivAt_matrixSandwich (L R H : ParameterMatrix) :
    HasFDerivAt (fun X : ParameterMatrix => L * X * R) (matrixSandwichCLM L R) H :=
  (matrixSandwichCLM L R).hasFDerivAt

theorem abs_det_matrixSandwichCLM_real (L R : ParameterMatrix) :
    |((matrixSandwichCLM L R).restrictScalars ℝ).det| = ‖L.det‖^4 * ‖R.det‖^4 := by
  exact abs_det_matrixSandwich_real L R

/-- The real derivative is the actual restriction of the complex derivative. -/
theorem hasFDerivAt_matrixSandwich_real (L R H : ParameterMatrix) :
    HasFDerivAt (fun X : ParameterMatrix => L * X * R)
      ((matrixSandwichCLM L R).restrictScalars ℝ) H :=
  (hasFDerivAt_matrixSandwich L R H).restrictScalars ℝ

/-- The two-complex-coordinate vector analogue used for column-fiber changes
of variables. This determinant formula also admits singular L. -/
theorem det_mulVec_real (L : ParameterMatrix) :
    ((Matrix.toLin' L).restrictScalars ℝ).det = Complex.normSq L.det := by
  rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_eq]
  rfl

theorem abs_det_mulVec_real (L : ParameterMatrix) :
    |((Matrix.toLin' L).restrictScalars ℝ).det| = ‖L.det‖^2 := by
  rw [det_mulVec_real, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq]

/-- Exact ordinary-Lebesgue pushforward for an invertible two-coordinate
complex linear map. Invertibility is used only for this measure statement. -/
theorem map_mulVec_volume (L : ParameterMatrix) (hL : L.det ≠ 0) :
    Measure.map (fun v : Fin 2 → ℂ => L *ᵥ v) volume =
      ENNReal.ofReal ((Complex.normSq L.det)⁻¹) • (volume : Measure (Fin 2 → ℂ)) := by
  have hd : ((Matrix.toLin' L).restrictScalars ℝ).det ≠ 0 := by
    rw [det_mulVec_real]
    exact mt Complex.normSq_eq_zero.mp hL
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Fin 2 → ℂ)) hd
  rw [det_mulVec_real, abs_of_nonneg (inv_nonneg.mpr (Complex.normSq_nonneg _))] at h
  exact h


/-- Exact entry-volume pushforward of an invertible matrix sandwich. -/
theorem map_matrixSandwich_volume (L R : ParameterMatrix)
    (hL : L.det ≠ 0) (hR : R.det ≠ 0) :
    Measure.map (fun H : ParameterMatrix => L * H * R) volume =
      ENNReal.ofReal ((‖L.det‖^4 * ‖R.det‖^4)⁻¹) •
        (volume : Measure ParameterMatrix) := by
  have hd : ((matrixSandwich L R).restrictScalars ℝ).det ≠ 0 := by
    rw [det_matrixSandwich_real]
    exact mt Complex.normSq_eq_zero.mp (mul_ne_zero (pow_ne_zero _ hL) (pow_ne_zero _ hR))
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure ParameterMatrix) hd
  rw [abs_inv, abs_det_matrixSandwich_real] at h
  exact h

/-- Transposition preserves the actual nested-Pi entry volume. This uses only
its real linear involution, not an orthogonal matrix inner-product convention. -/
theorem matrixTranspose_volume_preserving :
    MeasurePreserving (fun A : ParameterMatrix => Aᵀ) := by
  let e := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℂ
  have he : e.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    ext A i j
    rfl
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  have hne : e.toLinearMap.det ≠ 0 := by intro h; simp [h] at hd
  have ha : |e.toLinearMap.det| = 1 := by
    have hs : |e.toLinearMap.det|^2 = 1 := by rw [sq_abs, pow_two, hd]
    nlinarith [abs_nonneg e.toLinearMap.det]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure ParameterMatrix) hne
  rw [abs_inv, ha, inv_one, ENNReal.ofReal_one, one_smul] at hmap
  exact ⟨continuous_id.matrix_transpose.measurable, hmap⟩


end CVQKD.Resolution
