import CVQKD.Invariant.OrbitChart

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

/-- Nonzero chart witness: the first c-minor times the contraction determinant. -/
def orbitChartPolynomial (n : ℕ) (hn : 2 ≤ n) : MvPolynomial (PhysicalModes n) ℂ :=
  Matrix.det (fun i j : Fin 2 => X (Sum.inl (rowSplit n hn (Sum.inl i), j))) *
    Matrix.det (fun i j : Fin 2 => pairPolynomial n i j)

theorem eval_orbitChartPolynomial (n : ℕ) (hn : 2 ≤ n) (C D : Columns n) :
    eval (configuration n C D) (orbitChartPolynomial n hn) =
      (topChart n hn C).det * (C.transpose * D).det := by
  simp only [orbitChartPolynomial, map_mul, RingHom.map_det]
  congr 1
  · congr 1
    ext i j
    simp [configuration, topChart]
  · congr 1
    ext i j
    simp [pairPolynomial, configuration, Matrix.mul_apply, Matrix.transpose_apply]

theorem orbitChartPolynomial_ne_zero (n : ℕ) (hn : 2 ≤ n) :
    orbitChartPolynomial n hn ≠ 0 := by
  intro h
  have hv := eval_orbitChartPolynomial n hn (canonicalColumns n) (canonicalColumns n)
  rw [h, map_zero, topChart_canonical n hn, canonicalColumns_transpose_mul n hn,
    Matrix.det_one, mul_one] at hv
  exact zero_ne_one hv

/-- Actual polynomial first fundamental theorem for two c and two dual d
columns. The right-hand side uses the already existing pair polynomials.
This is the reverse inclusion; no generation hypothesis appears. -/
theorem fixed_polynomial_generated (n : ℕ) (hn : 2 ≤ n)
    (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p) :
    p = pairEmbedding n (pairRetraction n p) := by
  apply polynomial_eq_of_nonzero_locus p (pairEmbedding n (pairRetraction n p))
    (orbitChartPolynomial n hn) (orbitChartPolynomial_ne_zero n hn)
  intro x hx
  let C : Columns n := fun r i => x (Sum.inl (r,i))
  let D : Columns n := fun r j => x (Sum.inr (r,j))
  have hxCD : x = configuration n C D := by ext (ri | rj) <;> rfl
  rw [hxCD] at hx ⊢
  rw [eval_orbitChartPolynomial] at hx
  have ha : IsUnit (topChart n hn C) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hx).1)
  have hM : IsUnit (C.transpose * D) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hx).2)
  rw [eval_pairEmbedding, eval_pairRetraction]
  exact fixed_polynomial_on_chart n hn p hp C D ha hM

end CVQKD.Invariant
