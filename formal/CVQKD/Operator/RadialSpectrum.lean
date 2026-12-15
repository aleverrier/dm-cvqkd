import CVQKD.Operator.Domain
import CVQKD.Operator.RadialCoordinates

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

/-- Explicit trace/determinant lift; it orders the two roots, independently of
the existing spectral indexing convention. -/
def radialInvariantLift {E : Type*} (F : ℝ → ℝ → E) (s d : ℝ) : E :=
  F ((s+Real.sqrt (s^2-4*d))/2) ((s-Real.sqrt (s^2-4*d))/2)

theorem radialInvariantLift_sum_prod {E : Type*} (F : ℝ → ℝ → E)
    (hF : ∀ x y, F x y = F y x) (x y : ℝ) :
    radialInvariantLift F (x+y) (x*y) = F x y := by
  unfold radialInvariantLift
  rw [show (x+y)^2-4*(x*y)=(x-y)^2 by ring, Real.sqrt_sq_eq_abs]
  by_cases hxy : y ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    congr 1 <;> ring
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hxy))]
    convert! hF y x using 1
    congr 1 <;> ring

theorem measurable_radialInvariantLift
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (radialInvariantLift F)) := by
  unfold radialInvariantLift
  have hg : Measurable (fun p : ℝ × ℝ =>
    ((p.1+Real.sqrt (p.1^2-4*p.2))/2,(p.1-Real.sqrt (p.1^2-4*p.2))/2)) := by fun_prop
  exact hF.comp hg

theorem normSq_det_eq_singularSquares (A : ParameterMatrix) :
    Complex.normSq A.det = singularSquareX A * singularSquareY A := by
  have hd := congrArg Complex.re (det_self_mul_conjTranspose_singularSquares A)
  rw [Matrix.det_mul, Matrix.det_conjTranspose] at hd
  change (A.det * starRingEnd ℂ A.det).re = _ at hd
  rw [Complex.mul_conj, Complex.ofReal_re,
    Complex.ofReal_re] at hd
  exact hd

theorem radialInvariantLift_matrix {E : Type*} (F : ℝ → ℝ → E)
    (hF : ∀ x y, F x y = F y x) (A : ParameterMatrix) :
    radialInvariantLift F (A.conjTranspose*A).trace.re (Complex.normSq A.det) =
      F (singularSquareX A) (singularSquareY A) := by
  rw [trace_conjTranspose_mul_self_singularSquares, Complex.ofReal_re,
    normSq_det_eq_singularSquares, radialInvariantLift_sum_prod F hF]

theorem degreeProbability_symmetric (n k : ℕ) (x y : ℝ) :
    Gaussian.degreeProbability n k x y = Gaussian.degreeProbability n k y x := by
  unfold Gaussian.degreeProbability
  rw [mul_comm ((1-x)^n) ((1-y)^n)]
  congr 1
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa using Finset.mem_range.mp hj
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjk]
  ring

private theorem nonneg_pair_iff_sum_prod (x y : ℝ) :
    (0 ≤ x ∧ 0 ≤ y) ↔ (0 ≤ x+y ∧ 0 ≤ x*y) := by
  constructor
  · rintro ⟨hx,hy⟩; exact ⟨add_nonneg hx hy,mul_nonneg hx hy⟩
  · rintro ⟨hs,hp⟩
    rcases mul_nonneg_iff.mp hp with h | h
    · exact h
    · constructor <;> linarith [h.1,h.2]

private theorem posSemidef_two_iff_trace_det {A : ParameterMatrix} (hA : A.IsHermitian) :
    A.PosSemidef ↔ 0 ≤ A.trace.re ∧ 0 ≤ A.det.re := by
  have ht : A.trace.re = hA.eigenvalues 0+hA.eigenvalues 1 := by
    rw [hA.trace_eq_sum_eigenvalues, Fin.sum_univ_two]; simp
  have hd : A.det.re = hA.eigenvalues 0*hA.eigenvalues 1 := by
    rw [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two]; norm_cast
  rw [hA.posSemidef_iff_eigenvalues_nonneg, ht, hd, ← nonneg_pair_iff_sum_prod]
  constructor
  · intro h; exact ⟨h 0,h 1⟩
  · rintro ⟨h0,h1⟩ i; fin_cases i <;> assumption

theorem trace_scalar_defect_singularSquares (η : ℝ) (A : ParameterMatrix) :
    (((η:ℂ) • (1:ParameterMatrix) - A*A.conjTranspose).trace).re =
      (η-singularSquareX A)+(η-singularSquareY A) := by
  rw [Matrix.trace_sub, Matrix.trace_smul, trace_self_mul_conjTranspose_singularSquares]
  simp
  ring

private theorem det_scalar_sub_two (η : ℂ) (B : ParameterMatrix) :
    (η • (1:ParameterMatrix)-B).det = η^2-η*B.trace+B.det := by
  simp [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.trace, Fin.sum_univ_two]
  ring

theorem det_scalar_defect_singularSquares (η : ℝ) (A : ParameterMatrix) :
    (((η:ℂ) • (1:ParameterMatrix) - A*A.conjTranspose).det).re =
      (η-singularSquareX A)*(η-singularSquareY A) := by
  rw [det_scalar_sub_two, trace_self_mul_conjTranspose_singularSquares,
    det_self_mul_conjTranspose_singularSquares]
  norm_cast
  ring

theorem truncatedDomain_iff_singularSquares (η : ℝ) (A : ParameterMatrix) :
    A ∈ truncatedDomain η ↔ singularSquareX A ≤ η ∧ singularSquareY A ≤ η := by
  rw [truncatedDomain, mem_ofPred_eq,
    posSemidef_two_iff_trace_det ((Matrix.isHermitian_one.smul
      (show IsSelfAdjoint (η:ℂ) from by change star (η:ℂ) = (η:ℂ); simp)).sub
        (Matrix.isHermitian_mul_conjTranspose_self A)),
    trace_scalar_defect_singularSquares, det_scalar_defect_singularSquares,
    ← nonneg_pair_iff_sum_prod]
  exact and_congr sub_nonneg sub_nonneg

theorem matrixBall_iff_singularSquares (A : ParameterMatrix) :
    A ∈ matrixBall ↔ singularSquareX A < 1 ∧ singularSquareY A < 1 := by
  constructor
  · intro hA
    exact ⟨squaredSingularValue_lt_one A hA 0,squaredSingularValue_lt_one A hA 1⟩
  · rintro ⟨hx,hy⟩
    rw [matrixBall_eq_trace_det]
    change 0 < (1-A*A.conjTranspose).trace.re ∧ 0 < normalizingDeterminant A
    have ht := trace_scalar_defect_singularSquares 1 A
    simp only [Complex.ofReal_one, one_smul] at ht
    rw [ht]
    exact ⟨add_pos (sub_pos.mpr hx) (sub_pos.mpr hy),
      mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)⟩

end CVQKD.Operator
