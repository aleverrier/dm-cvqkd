import CVQKD.Discrete.Radial.Pair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

open MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

def photons (M : Type*) (p : ℕ → Prop) : Space M →L[ℂ] Space M :=
  occupationProjection (fun d : Occupation M => p d.degree)

def gradeList (M : Type*) [Fintype M] (q : ℕ) :=
  (Finsupp.finite_of_degree_le (σ := M) q).toFinset.filter (fun d => d.degree = q)

def gradePoly (q : ℕ) (x : Space M) : MvPolynomial M ℂ :=
  ∑ d ∈ gradeList M q, monomial d (x d / (occupationWeight d : ℂ))

omit [DecidableEq M] in
theorem gradePoly_homogeneous (q : ℕ) (x : Space M) : (gradePoly q x).IsHomogeneous q := by
  apply IsHomogeneous.sum
  intro i hi
  exact isHomogeneous_monomial _ (Finset.mem_filter.mp hi).2

theorem gradePoly_vector (q : ℕ) (x : Space M) :
    polynomialVector (gradePoly q x) = photons M (· = q) x := by
  apply lp.ext
  funext d
  simp only [polynomialVector_apply, gradePoly, coeff_sum, coeff_monomial,
    photons, occupationProjection_apply]
  rw [Finset.sum_ite_eq']
  simp only [gradeList, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  by_cases h : d.degree = q
  · rw [if_pos ⟨h.le,h⟩,if_pos h]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (occupationWeight_pos d).ne')
  · simp [h]

theorem gradePoly_rotation (q : ℕ) (U : Matrix.unitaryGroup M ℂ) (x : Space M) :
    gradePoly q (secondQuantization U x) = linearSubstitution U (gradePoly q x) := by
  apply polynomialVector_injective
  rw [gradePoly_vector,← secondQuantization_polynomial,gradePoly_vector,photons,
    ← comp_apply,← secondQuantization_commutes_degreeProjection U (· = q),comp_apply]

def raisedGrade (n q : ℕ) : Space (ABModes n) →L[ℂ] Space (ABModes n) :=
  ∑ d ∈ gradeList (ABModes n) q, InnerProductSpace.rankOne ℂ
    (polynomialVector (radialPair n * monomial d (occupationWeight d : ℂ)⁻¹))
    (occupationKet d)

theorem raisedGrade_apply (n q : ℕ) (x : Space (ABModes n)) :
    raisedGrade n q x = polynomialVector (radialPair n * gradePoly q x) := by
  rw [raisedGrade, sum_apply, gradePoly,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [InnerProductSpace.rankOne_apply,occupationKet_inner_vector,← map_smul,
    ← mul_smul_comm,← map_smul,smul_eq_mul,div_eq_mul_inv]

end CVQKD.Discrete
