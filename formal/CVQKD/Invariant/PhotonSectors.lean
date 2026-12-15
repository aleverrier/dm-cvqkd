import CVQKD.Invariant.PassiveAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
theorem linearSubstitution_homogeneous (A : Matrix M M ℂ) {p : MvPolynomial M ℂ}
    {q : ℕ} (hp : p.IsHomogeneous q) : (linearSubstitution A p).IsHomogeneous q := by
  have h := hp.aeval (fun i => ∑ j, A j i • X j) (n := 1) (fun i =>
    IsHomogeneous.sum _ _ _ (fun j _ => by
      rw [smul_eq_C_mul]
      exact (isHomogeneous_X ℂ j).C_mul (A j i)))
  simpa only [one_mul, linearSubstitution] using h

omit [Fintype M] in
theorem homogeneous_vector_projection {p : MvPolynomial M ℂ} {q : ℕ}
    (hp : p.IsHomogeneous q) (P : ℕ → Prop) :
    occupationProjection (fun d : Occupation M => P d.degree) (polynomialVector p) =
      if P q then polynomialVector p else 0 := by
  classical
  apply lp.ext
  funext d
  rw [occupationProjection_apply]
  by_cases hd : d.degree = q
  · split_ifs <;> simp_all
  · have hz : polynomialVector p d = 0 := by simp [polynomialVector_apply, hp.coeff_eq_zero hd]
    split_ifs <;> simp_all

theorem secondQuantization_commutes_degreeProjection (U : Matrix.unitaryGroup M ℂ)
    (P : ℕ → Prop) :
    (secondQuantization U).comp (occupationProjection (fun d : Occupation M => P d.degree)) =
      (occupationProjection (fun d : Occupation M => P d.degree)).comp (secondQuantization U) := by
  classical
  ext x : 1
  refine (polynomialVector_denseRange (M := M)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, ContinuousLinearMap.comp_apply] at *
  | monomial d a =>
    simp only [ContinuousLinearMap.comp_apply, secondQuantization_polynomial]
    have hd : (monomial d a : MvPolynomial M ℂ).IsHomogeneous d.degree :=
      isHomogeneous_monomial a rfl
    rw [homogeneous_vector_projection hd,
      homogeneous_vector_projection (linearSubstitution_homogeneous U hd)]
    split_ifs
    · exact secondQuantization_polynomial U _
    · exact map_zero _

theorem passiveAction_commutes_photonProjection (n : ℕ) (U : ModeUnitary n) (q : ℕ) :
    (passiveAction n U).comp (physicalPhotonProjection n q) =
      (physicalPhotonProjection n q).comp (passiveAction n U) :=
  secondQuantization_commutes_degreeProjection (passiveUnitary n U) (fun j => j = q)

theorem passiveAction_commutes_photonCutoff (n : ℕ) (U : ModeUnitary n) (Q : ℕ) :
    (passiveAction n U).comp (physicalPhotonCutoff n Q) =
      (physicalPhotonCutoff n Q).comp (passiveAction n U) :=
  secondQuantization_commutes_degreeProjection (passiveUnitary n U) (fun j => j ≤ Q)

/-- Every actual finite photon cutoff vector is a polynomial vector. -/
def photonCutoffPolynomial (n Q : ℕ) (x : PhysicalSpace n) :
    MvPolynomial (PhysicalModes n) ℂ :=
  ∑ d ∈ (Finsupp.finite_of_degree_le (σ := PhysicalModes n) Q).toFinset,
    monomial d (x d / (occupationWeight d : ℂ))

theorem polynomialVector_photonCutoffPolynomial (n Q : ℕ) (x : PhysicalSpace n) :
    polynomialVector (photonCutoffPolynomial n Q x) = physicalPhotonCutoff n Q x := by
  classical
  apply lp.ext
  funext d
  simp only [polynomialVector_apply, photonCutoffPolynomial, coeff_sum, coeff_monomial,
    physicalPhotonCutoff, occupationProjection_apply]
  rw [Finset.sum_ite_eq']
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (occupationWeight_pos d).ne')
  · simp

theorem finitePhotonCutoff_has_polynomial (n Q : ℕ) (x : PhysicalSpace n)
    (hx : physicalPhotonCutoff n Q x = x) :
    ∃ p : MvPolynomial (PhysicalModes n) ℂ, polynomialVector p = x :=
  ⟨photonCutoffPolynomial n Q x, (polynomialVector_photonCutoffPolynomial n Q x).trans hx⟩

end CVQKD.Invariant
