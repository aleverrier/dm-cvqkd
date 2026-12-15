import CVQKD.Purification.CutoffAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant MvPolynomial Matrix
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
theorem conjugate_substitution (A : Matrix M M ℂ) (p : MvPolynomial M ℂ) :
    MvPolynomial.map (starRingEnd ℂ) (linearSubstitution A p) =
      linearSubstitution (A.map (starRingEnd ℂ)) (MvPolynomial.map (starRingEnd ℂ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, linearSubstitution_X, map_sum, map_X, Matrix.map_apply, hp]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [MvPolynomial.smul_eq_C_mul]

omit [Fintype M] in
theorem polynomialVector_conjugate (p : MvPolynomial M ℂ) (d : Occupation M) :
    polynomialVector (MvPolynomial.map (starRingEnd ℂ) p) d = conj (polynomialVector p d) := by
  simp [polynomialVector_apply, MvPolynomial.coeff_map]

/-- The canonical conjugate copy uses entrywise conjugation, not the adjoint
representation. Occupation weights are real, so the same convention lifts. -/
theorem secondQuantization_conjugate_ket (U : Matrix.unitaryGroup M ℂ)
    (a b : Occupation M) :
    secondQuantization (Matrix.UnitaryGroup.map_star U) (occupationKet b) a =
      conj (secondQuantization U (occupationKet b) a) := by
  let p : MvPolynomial M ℂ := monomial b (occupationWeight b : ℂ)⁻¹
  have hp : polynomialVector p = occupationKet b := by
    simp only [p, polynomialVector_monomial, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (occupationWeight_pos b).ne'), one_smul]
  have hpc : MvPolynomial.map (starRingEnd ℂ) p = p := by
    simp [p]
  rw [← hp, secondQuantization_polynomial, secondQuantization_polynomial]
  rw [← polynomialVector_conjugate, conjugate_substitution, hpc]
  rfl

theorem cutoffUnitary_conjugate (K : ℕ) (U : Matrix.unitaryGroup M ℂ) :
    (cutoffUnitary M K (Matrix.UnitaryGroup.map_star U)).val =
      (cutoffUnitary M K U).val.map (starRingEnd ℂ) := by
  ext a b
  simpa only [Matrix.map_apply, cutoffUnitary_apply] using
    secondQuantization_conjugate_ket U a.val b.val

end CVQKD.Purification
