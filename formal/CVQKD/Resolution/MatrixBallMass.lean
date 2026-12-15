import CVQKD.Resolution.WeightedMeasure
import CVQKD.Resolution.MatrixJacobian
import CVQKD.Resolution.UnitBall
import CVQKD.Resolution.BallAlgebra
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact determinant-weight mass on the literal complex 2×2 matrix ball.
The column substitution `(z,v) ↦ [z, sqrt(I-zz†)v]` has real fiber Jacobian
`1-‖z‖²` and determinant defect `(1-‖z‖²)(1-‖v‖²)`. Both claims and the domain
bijection are proved below. Ordinary coordinate-volume preservation, actual
integrability and Fubini reduce the integral to the checked C² unit-ball masses.
No reproducing-kernel or resolution identity is assumed. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

def columnMatrix (z w : TwoComplex) : ParameterMatrix := fun i => ![z i, w i]

@[simp] theorem columnMatrix_zero (z : TwoComplex) (i : Fin 2) :
    columnMatrix z 0 i 0 = z i := rfl

@[simp] theorem columnMatrix_one (z w : TwoComplex) (i : Fin 2) :
    columnMatrix z w i 1 = w i := rfl

theorem columnMatrix_mul_conjTranspose (z w : TwoComplex) :
    columnMatrix z w * (columnMatrix z w).conjTranspose =
      vecMulVec (fun i => z i) (star (fun i => z i)) +
        vecMulVec (fun i => w i) (star (fun i => w i)) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, columnMatrix, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply]

theorem column_defect_det (z : TwoComplex) :
    (leftDefect (columnMatrix z 0)).det = (1 - ‖z‖ ^ 2 : ℝ) := by
  rw [leftDefect, columnMatrix_mul_conjTranspose]
  rw [Matrix.det_fin_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Matrix.sub_apply, Matrix.vecMulVec_apply]
  ring_nf
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem column_defect_trace (z : TwoComplex) :
    (leftDefect (columnMatrix z 0)).trace.re = 2 - ‖z‖ ^ 2 := by
  rw [leftDefect, columnMatrix_mul_conjTranspose]
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.vecMulVec_apply, EuclideanSpace.norm_sq_eq, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

theorem columnMatrix_zero_mem_iff (z : TwoComplex) :
    columnMatrix z 0 ∈ matrixBall ↔ ‖z‖ < 1 := by
  rw [matrixBall_eq_trace_det]
  change (0 < (leftDefect (columnMatrix z 0)).trace.re ∧
    0 < normalizingDeterminant (columnMatrix z 0)) ↔ _
  rw [column_defect_trace, normalizingDeterminant_eq_re_det]
  change (0 < 2 - ‖z‖ ^ 2 ∧ 0 < (leftDefect (columnMatrix z 0)).det.re) ↔ _
  rw [column_defect_det, Complex.ofReal_re]
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; constructor <;> nlinarith [norm_nonneg z]

def columnRoot (z : TwoComplex) : ParameterMatrix := leftRoot (columnMatrix z 0)

def columnTransform (z v : TwoComplex) : TwoComplex := (columnRoot z).toEuclideanLin v

theorem columnRoot_mul_self (z : TwoComplex) (hz : ‖z‖ < 1) :
    columnRoot z * columnRoot z = leftDefect (columnMatrix z 0) :=
  leftRoot_mul_self _ ((columnMatrix_zero_mem_iff z).mpr hz)

theorem columnRoot_hermitian (z : TwoComplex) : (columnRoot z).IsHermitian :=
  leftRoot_hermitian _

theorem columnRoot_isUnit (z : TwoComplex) (hz : ‖z‖ < 1) : IsUnit (columnRoot z) :=
  leftRoot_isUnit _ ((columnMatrix_zero_mem_iff z).mpr hz)

theorem columnTransform_outer (z v : TwoComplex) :
    vecMulVec (fun i => columnTransform z v i) (star (fun i => columnTransform z v i)) =
      columnRoot z * vecMulVec (fun i => v i) (star (fun i => v i)) * columnRoot z := by
  change vecMulVec (columnRoot z *ᵥ v.ofLp) (star (columnRoot z *ᵥ v.ofLp)) = _
  rw [Matrix.star_mulVec, (columnRoot_hermitian z).eq,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

theorem leftDefect_columnTransform (z v : TwoComplex) (hz : ‖z‖ < 1) :
    leftDefect (columnMatrix z (columnTransform z v)) =
      columnRoot z * leftDefect (columnMatrix v 0) * columnRoot z := by
  have hroot := columnRoot_mul_self z hz
  simp only [leftDefect, columnMatrix_mul_conjTranspose] at hroot ⊢
  have hz0 : vecMulVec (fun _ : Fin 2 => (0 : ℂ)) (star (fun _ : Fin 2 => (0 : ℂ))) = 0 := by
    ext i j
    simp [Matrix.vecMulVec]
  simp only [PiLp.zero_apply, hz0, add_zero] at hroot ⊢
  rw [columnTransform_outer, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hroot]
  noncomm_ring

theorem columnTransform_mem_iff (z v : TwoComplex) (hz : ‖z‖ < 1) :
    columnMatrix z (columnTransform z v) ∈ matrixBall ↔ ‖v‖ < 1 := by
  change (leftDefect (columnMatrix z (columnTransform z v))).PosDef ↔ _
  rw [leftDefect_columnTransform z v hz]
  have h := (columnRoot_isUnit z hz).posDef_star_left_conjugate_iff
    (x := leftDefect (columnMatrix v 0))
  rw [Matrix.star_eq_conjTranspose, (columnRoot_hermitian z).eq] at h
  rw [h]
  exact columnMatrix_zero_mem_iff v

theorem normalizingDeterminant_columnTransform (z v : TwoComplex) (hz : ‖z‖ < 1) :
    normalizingDeterminant (columnMatrix z (columnTransform z v)) =
      (1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
  rw [normalizingDeterminant_eq_re_det]
  change (leftDefect (columnMatrix z (columnTransform z v))).det.re = _
  rw [leftDefect_columnTransform z v hz, Matrix.det_mul, Matrix.det_mul]
  have hdet : (columnRoot z).det * (columnRoot z).det = (1 - ‖z‖ ^ 2 : ℝ) := by
    rw [← Matrix.det_mul, columnRoot_mul_self z hz, column_defect_det]
  rw [mul_right_comm, hdet, column_defect_det, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem normSq_det_columnRoot (z : TwoComplex) (hz : ‖z‖ < 1) :
    Complex.normSq (columnRoot z).det = 1 - ‖z‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj]
  have hc : starRingEnd ℂ (columnRoot z).det = (columnRoot z).det := by
    change star ((columnRoot z).det) = _
    rw [← Matrix.det_conjTranspose, (columnRoot_hermitian z).eq]
  rw [hc, ← Matrix.det_mul, columnRoot_mul_self z hz, column_defect_det]

theorem first_column_norm_lt_one {z w : TwoComplex}
    (hA : columnMatrix z w ∈ matrixBall) : ‖z‖ < 1 := by
  have h := ((conjTranspose_mem_matrixBall_iff _).mpr hA).diag_pos (i := (0 : Fin 2))
  have hr := (Complex.pos_iff.mp h).1
  have hs : 0 < 1 - ‖z‖ ^ 2 := by
    simpa [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, columnMatrix, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      -Complex.ofReal_pow] using hr
  nlinarith [norm_nonneg z]

theorem columnMatrix_volume_preserving :
    MeasurePreserving (fun p : TwoComplex × TwoComplex => columnMatrix p.1 p.2) := by
  have hp := twoComplex_volume_preserving_coordinates.prod
    twoComplex_volume_preserving_coordinates
  have hr := (volume_preserving_finTwoArrow (Fin 2 → ℂ)).symm.comp hp
  have hc := matrixTranspose_volume_preserving.comp hr
  convert hc using 1
  funext p
  ext i j
  fin_cases j <;> rfl
  exact Measure.volume_eq_prod _ _

theorem map_toEuclideanLin_volume (L : ParameterMatrix) (hL : L.det ≠ 0) :
    Measure.map (L.toEuclideanLin : TwoComplex → TwoComplex) volume =
      ENNReal.ofReal ((Complex.normSq L.det)⁻¹) • (volume : Measure TwoComplex) := by
  have hd : ((L.toEuclideanLin).restrictScalars ℝ).det = Complex.normSq L.det := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLpLin, Algebra.norm_complex_eq]
    rfl
  have hne : ((L.toEuclideanLin).restrictScalars ℝ).det ≠ 0 := by
    rw [hd]
    exact mt Complex.normSq_eq_zero.mp hL
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure TwoComplex) hne
  rw [hd, abs_of_nonneg (inv_nonneg.mpr (Complex.normSq_nonneg _))] at h
  exact h

theorem integral_comp_columnTransform (z : TwoComplex) (hz : ‖z‖ < 1)
    (f : TwoComplex → ℝ) (hf : StronglyMeasurable f) :
    (∫ w, f w) = (1 - ‖z‖ ^ 2) * ∫ v, f (columnTransform z v) := by
  have hdet : (columnRoot z).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (columnRoot_isUnit z hz))
  have hmap := map_toEuclideanLin_volume (columnRoot z) hdet
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure TwoComplex))
    (columnRoot z).toEuclideanLin.toContinuousLinearMap.continuous.measurable hf
  change (∫ y, f y ∂Measure.map ((columnRoot z).toEuclideanLin : TwoComplex → TwoComplex) volume) = _ at hi
  rw [hmap, integral_smul_measure, normSq_det_columnRoot z hz,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by nlinarith [norm_nonneg z]))] at hi
  change (1 - ‖z‖ ^ 2)⁻¹ * (∫ w, f w) = ∫ v, f (columnTransform z v) at hi
  have hd : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  rw [← hi]
  field_simp

@[fun_prop] theorem continuous_columnMatrix :
    Continuous (fun p : TwoComplex × TwoComplex => columnMatrix p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases j
  · change Continuous (fun p : TwoComplex × TwoComplex => p.1.ofLp i)
    fun_prop
  · change Continuous (fun p : TwoComplex × TwoComplex => p.2.ofLp i)
    fun_prop

def matrixBallWeight (m : ℕ) : ParameterMatrix → ℝ :=
  matrixBall.indicator (fun A => normalizingDeterminant A ^ m)

theorem stronglyMeasurable_matrixBallWeight (m : ℕ) :
    StronglyMeasurable (matrixBallWeight m) :=
  (continuous_normalizingDeterminant.pow m).stronglyMeasurable.indicator measurableSet_matrixBall

theorem integrable_matrixBallWeight (m : ℕ) : Integrable (matrixBallWeight m) := by
  have hi : IntegrableOn (fun A : ParameterMatrix => normalizingDeterminant A ^ m)
      matrixBall volume :=
    ((continuous_normalizingDeterminant.pow m).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ParameterMatrix) 1)).mono_set matrixBall_subset_closedBall
  exact (integrable_indicator_iff measurableSet_matrixBall).mpr hi

theorem matrixBallWeight_columnTransform (m : ℕ) (z v : TwoComplex) (hz : ‖z‖ < 1) :
    matrixBallWeight m (columnMatrix z (columnTransform z v)) =
      (1 - ‖z‖ ^ 2) ^ m * (Metric.ball (0 : TwoComplex) 1).indicator
        (fun v => (1 - ‖v‖ ^ 2) ^ m) v := by
  by_cases hv : ‖v‖ < 1
  · rw [matrixBallWeight, Set.indicator_of_mem ((columnTransform_mem_iff z v hz).mpr hv),
      Set.indicator_of_mem (by simpa only [Metric.mem_ball, dist_zero_right] using hv),
      normalizingDeterminant_columnTransform z v hz, mul_pow]
  · rw [matrixBallWeight, Set.indicator_of_notMem
      (fun h => hv ((columnTransform_mem_iff z v hz).mp h)),
      Set.indicator_of_notMem (by simpa only [Metric.mem_ball, dist_zero_right] using hv), mul_zero]

theorem integral_matrixBallWeight_column (m : ℕ) (z : TwoComplex) :
    (∫ w, matrixBallWeight m (columnMatrix z w)) =
      (Metric.ball (0 : TwoComplex) 1).indicator
        (fun z => (1 - ‖z‖ ^ 2) ^ (m + 1) *
          (Real.pi ^ 2 / (((m : ℝ) + 1) * (m + 2)))) z := by
  by_cases hz : ‖z‖ < 1
  · rw [Set.indicator_of_mem (by simpa only [Metric.mem_ball, dist_zero_right] using hz)]
    have hf : StronglyMeasurable (fun w => matrixBallWeight m (columnMatrix z w)) :=
      (stronglyMeasurable_matrixBallWeight m).comp_measurable
        (continuous_columnMatrix.comp (continuous_const.prodMk continuous_id)).measurable
    rw [integral_comp_columnTransform z hz _ hf]
    simp_rw [matrixBallWeight_columnTransform m z _ hz]
    rw [integral_const_mul, integral_indicator measurableSet_ball, integral_unitBall_weight,
      pow_succ]
    ring
  · rw [Set.indicator_of_notMem (by simpa only [Metric.mem_ball, dist_zero_right] using hz)]
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall (fun w => Set.indicator_of_notMem
      (fun h => hz (first_column_norm_lt_one h)) _)

theorem integral_matrixBall_det_weight (m : ℕ) :
    (∫ A in matrixBall, normalizingDeterminant A ^ m) =
      Real.pi ^ 4 / (((m : ℝ) + 1) * (m + 2) ^ 2 * (m + 3)) := by
  have hi := columnMatrix_volume_preserving.integrable_comp_of_integrable
    (integrable_matrixBallWeight m)
  rw [Measure.volume_eq_prod] at hi
  dsimp only [Function.comp_def] at hi
  have hc := integral_map_of_stronglyMeasurable columnMatrix_volume_preserving.measurable
    (stronglyMeasurable_matrixBallWeight m) (μ := volume)
  rw [columnMatrix_volume_preserving.map_eq] at hc
  rw [← integral_indicator measurableSet_matrixBall]
  change (∫ A, matrixBallWeight m A) = _
  rw [hc, Measure.volume_eq_prod, integral_prod _ hi]
  simp_rw [integral_matrixBallWeight_column]
  rw [integral_indicator measurableSet_ball, integral_mul_const, integral_unitBall_weight]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hm1, hm2, hm3]
  ring

theorem integral_weightedDensity {n : ℕ} (hn : 4 ≤ n) :
    (∫ A in matrixBall, weightedDensity n A) = 1 := by
  change (∫ A in matrixBall,
    Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) = _
  rw [integral_const_mul, integral_matrixBall_det_weight]
  rw [Nat.cast_sub hn]
  norm_num only [Nat.cast_ofNat]
  unfold Gaussian.aN
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have h1 : (n : ℝ) - 4 + 1 = n - 3 := by ring
  have h2 : (n : ℝ) - 4 + 2 = n - 2 := by ring
  have h3 : (n : ℝ) - 4 + 3 = n - 1 := by ring
  rw [h1, h2, h3]
  field_simp

theorem weightedMeasure_real_univ {n : ℕ} (hn : 4 ≤ n) :
    (weightedMeasure n).real Set.univ = 1 := by
  have hi := integral_weightedMeasure hn (fun _ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at hi
  rw [hi, integral_weightedDensity hn]

theorem weightedMeasure_probability {n : ℕ} (hn : 4 ≤ n) :
    IsProbabilityMeasure (weightedMeasure n) := by
  refine ⟨?_⟩
  exact (ENNReal.toReal_eq_one_iff _).mp (weightedMeasure_real_univ hn)

end CVQKD.Resolution
