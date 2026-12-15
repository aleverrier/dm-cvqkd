import CVQKD.Invariant.ModeRegrouping

noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

@[simp] theorem polynomialVector_variable {M : Type*} [DecidableEq M] (i : M) :
    polynomialVector (X i : MvPolynomial M ℂ) = occupationKet (Finsupp.single i 1) := by
  rw [X, polynomialVector_monomial]
  simp [occupationWeight, occupationFactorial, Finsupp.prod_single_index]

theorem passiveAction_c_ket (n : ℕ) (U : ModeUnitary n) (r : Fin n) (i : Fin 2) :
    passiveAction n U (occupationKet (Finsupp.single (Sum.inl (r,i)) 1)) =
      ∑ s, U s r • occupationKet (Finsupp.single (Sum.inl (s,i)) 1) := by
  rw [← polynomialVector_variable, passiveAction_polynomial, passiveSubstitution_c]
  simp only [map_sum, map_smul, polynomialVector_variable]

theorem passiveAction_d_ket (n : ℕ) (U : ModeUnitary n) (r : Fin n) (j : Fin 2) :
    passiveAction n U (occupationKet (Finsupp.single (Sum.inr (r,j)) 1)) =
      ∑ s, conj (U s r) • occupationKet (Finsupp.single (Sum.inr (s,j)) 1) := by
  rw [← polynomialVector_variable, passiveAction_polynomial, passiveSubstitution_d]
  simp only [map_sum, map_smul, polynomialVector_variable]

/-- A=c₁ and B=d₁, in the original physical mode labels. -/
def abPhotonDegree {n : ℕ} (d : Occupation (PhysicalModes n)) : ℕ :=
  ∑ r, (d (Sum.inl (r,0)) + d (Sum.inr (r,0)))

/-- A′=d₂ and B′=c₂, in the original physical mode labels. -/
def copyPhotonDegree {n : ℕ} (d : Occupation (PhysicalModes n)) : ℕ :=
  ∑ r, (d (Sum.inl (r,1)) + d (Sum.inr (r,1)))

theorem ab_add_copy_degree {n : ℕ} (d : Occupation (PhysicalModes n)) :
    abPhotonDegree d + copyPhotonDegree d = d.degree := by
  simp only [abPhotonDegree, copyPhotonDegree, Finsupp.degree_eq_sum,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.sum_add_distrib]
  omega

def abPhotonCutoff (n K : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  occupationProjection (fun d : Occupation (PhysicalModes n) => abPhotonDegree d ≤ K)

def copyPhotonCutoff (n K : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  occupationProjection (fun d : Occupation (PhysicalModes n) => copyPhotonDegree d ≤ K)

/-- Separate AB and canonical-copy supports imply total support 2K. No converse
or equality between these three different cutoffs is asserted. -/
theorem separate_cutoffs_imply_total (n K : ℕ) (Ψ : PhysicalSpace n)
    (hAB : abPhotonCutoff n K Ψ = Ψ) (hcopy : copyPhotonCutoff n K Ψ = Ψ) :
    physicalPhotonCutoff n (2 * K) Ψ = Ψ := by
  apply lp.ext
  funext d
  simp only [physicalPhotonCutoff, occupationProjection_apply]
  split_ifs with hd
  · rfl
  · have hab := congrArg (fun x : PhysicalSpace n => x d) hAB
    have hc := congrArg (fun x : PhysicalSpace n => x d) hcopy
    simp only [abPhotonCutoff, occupationProjection_apply] at hab
    simp only [copyPhotonCutoff, occupationProjection_apply] at hc
    have hdeg := ab_add_copy_degree d
    by_cases ha : abPhotonDegree d ≤ K
    · have hc' : ¬copyPhotonDegree d ≤ K := by omega
      simpa only [if_neg hc'] using hc
    · simpa only [if_neg ha] using hab

end CVQKD.Invariant
