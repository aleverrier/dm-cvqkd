import CVQKD.Resolution.Sectors
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

scoped instance : MeasureSpace ParameterMatrix :=
  inferInstanceAs (MeasureSpace (Fin 2 → Fin 2 → ℂ))
open scoped CVQKD.Resolution
scoped instance : BorelSpace ParameterMatrix :=
  inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℂ))
scoped instance parameterMatrixFiniteMeasureOnCompacts : IsFiniteMeasureOnCompacts (volume : Measure ParameterMatrix) :=
  inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin 2 → Fin 2 → ℂ)))

/-- The literal invariant measure, with ordinary real/imaginary volume on each entry. -/
def manuscriptMeasure (n : ℕ) : Measure ParameterMatrix :=
  ((volume : Measure ParameterMatrix).restrict matrixBall).withDensity
    (fun A => ENNReal.ofReal
      (CVQKD.Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant A)⁻¹ ^ 4))

/-- The determinant definition via the actual spectrum equals the coordinate polynomial. -/
theorem normalizingDeterminant_eq_re_det (A : ParameterMatrix) :
    normalizingDeterminant A = (1 - A * A.conjTranspose).det.re := by
  rw [det_one_sub_self_mul_conjTranspose, Complex.ofReal_re]
  rfl

@[fun_prop] theorem continuous_normalizingDeterminant : Continuous normalizingDeterminant := by
  change Continuous (fun A : ParameterMatrix => normalizingDeterminant A)
  simp_rw [normalizingDeterminant_eq_re_det]
  exact Complex.continuous_re.comp (continuous_const.sub (continuous_id.matrix_mul
    continuous_id.matrix_conjTranspose)).matrix_det

private theorem posDef_two_iff_trace_det {A : ParameterMatrix} (hA : A.IsHermitian) :
    A.PosDef ↔ 0 < A.trace.re ∧ 0 < A.det.re := by
  have ht : A.trace.re = hA.eigenvalues 0 + hA.eigenvalues 1 := by
    rw [hA.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    simp
  have hd : A.det.re = hA.eigenvalues 0 * hA.eigenvalues 1 := by
    rw [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    norm_cast
  rw [hA.posDef_iff_eigenvalues_pos, ht, hd]
  constructor
  · intro h
    exact ⟨add_pos (h 0) (h 1), mul_pos (h 0) (h 1)⟩
  · rintro ⟨hs, hp⟩ i
    have h0 : 0 < hA.eigenvalues 0 := by nlinarith
    have h1 : 0 < hA.eigenvalues 1 := by nlinarith
    fin_cases i <;> assumption

theorem matrixBall_eq_trace_det : matrixBall =
    {A : ParameterMatrix | 0 < (1 - A * A.conjTranspose).trace.re ∧
      0 < normalizingDeterminant A} := by
  ext A
  change (1 - A * A.conjTranspose).PosDef ↔
    0 < (1 - A * A.conjTranspose).trace.re ∧ 0 < normalizingDeterminant A
  rw [normalizingDeterminant_eq_re_det,
    posDef_two_iff_trace_det (Matrix.isHermitian_one.sub
      (Matrix.isHermitian_mul_conjTranspose_self A))]

theorem isOpen_matrixBall : IsOpen matrixBall := by
  rw [matrixBall_eq_trace_det]
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.sub
      (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)).matrix_trace)
  · exact isOpen_lt continuous_const continuous_normalizingDeterminant

theorem measurableSet_matrixBall : MeasurableSet matrixBall := isOpen_matrixBall.measurableSet

theorem normalizingDeterminant_pos_of_mem {A : ParameterMatrix} (hA : A ∈ matrixBall) :
    0 < normalizingDeterminant A := normalizingDeterminant_pos A hA

theorem normalizingDeterminant_le_one {A : ParameterMatrix} (hA : A ∈ matrixBall) :
    normalizingDeterminant A ≤ 1 := by
  rcases singularSquares_mem_Ico A hA with ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
  unfold normalizingDeterminant
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy1.le)]

/-- Entrywise strict bounds follow from the actual positive-definite Gram defect. -/
theorem norm_entry_lt_one {A : ParameterMatrix} (hA : A ∈ matrixBall) (i j : Fin 2) :
    ‖A i j‖ < 1 := by
  have h := (hA.diag_pos (i := i))
  have hr := (Complex.pos_iff.mp h).1
  have hs : 0 < 1 - (‖A i 0‖ ^ 2 + ‖A i 1‖ ^ 2) := by
    simpa [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hr
  fin_cases j
  · change ‖A i 0‖ < 1
    nlinarith [norm_nonneg (A i 0), sq_nonneg ‖A i 1‖]
  · change ‖A i 1‖ < 1
    nlinarith [norm_nonneg (A i 1), sq_nonneg ‖A i 0‖]

theorem matrixBall_subset_closedBall : matrixBall ⊆ Metric.closedBall (0 : ParameterMatrix) 1 := by
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Matrix.norm_le_iff (by norm_num)).mpr
  intro i j
  exact (norm_entry_lt_one hA i j).le

theorem isBounded_matrixBall : Bornology.IsBounded matrixBall :=
  Metric.isBounded_closedBall.subset matrixBall_subset_closedBall

theorem finite_volume_matrixBall : volume matrixBall < ⊤ := by
  have : IsFiniteMeasureOnCompacts (volume : Measure ParameterMatrix) :=
    parameterMatrixFiniteMeasureOnCompacts
  exact isBounded_matrixBall.measure_lt_top

end CVQKD.Resolution
