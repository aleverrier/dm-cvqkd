import CVQKD.Invariant.PhotonSectors
import Mathlib.Topology.Algebra.MvPolynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Finite polynomial in the one-particle matrix entries for each transformed coefficient. -/
def universalSubstitution : MvPolynomial M ℂ →+* MvPolynomial M (MvPolynomial (M × M) ℂ) :=
  eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i => ∑ j, MvPolynomial.C (MvPolynomial.X (j,i)) * MvPolynomial.X j)

omit [DecidableEq M] in
theorem map_universalSubstitution (A : Matrix M M ℂ) (p : MvPolynomial M ℂ) :
    MvPolynomial.map (eval (fun ij => A ij.1 ij.2)) (universalSubstitution p) =
      linearSubstitution A p := by
  have h : (MvPolynomial.map (eval (fun ij => A ij.1 ij.2))).comp
      (universalSubstitution (M := M)) = (linearSubstitution A).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [universalSubstitution]
    · intro i
      simp [universalSubstitution, linearSubstitution_X, smul_eq_C_mul]
  exact RingHom.congr_fun h p

omit [DecidableEq M] in
theorem continuous_substitution_coefficient (p : MvPolynomial M ℂ) (d : Occupation M) :
    Continuous (fun A : Matrix M M ℂ => coeff d (linearSubstitution A p)) := by
  have h (A : Matrix M M ℂ) : coeff d (linearSubstitution A p) =
      eval (fun ij => A ij.1 ij.2) (coeff d (universalSubstitution p)) := by
    rw [← map_universalSubstitution A p, coeff_map]
  simp_rw [h]
  exact (MvPolynomial.continuous_eval (p := coeff d (universalSubstitution p))).comp (by fun_prop)

omit [Fintype M] in
theorem finite_occupation_expansion (s : Finset (Occupation M)) (x : Space M)
    (hx : ∀ d ∉ s, x d = 0) : x = ∑ d ∈ s, x d • occupationKet d := by
  apply lp.ext
  funext d
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    occupationKet_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · exact hx d hd

theorem continuous_substitution_homogeneous {p : MvPolynomial M ℂ} {q : ℕ}
    (hp : p.IsHomogeneous q) :
    Continuous (fun A : Matrix M M ℂ => polynomialVector (linearSubstitution A p)) := by
  let s := (Finsupp.finite_of_degree_eq (σ := M) q).toFinset
  have hx (A : Matrix M M ℂ) : polynomialVector (linearSubstitution A p) =
      ∑ d ∈ s, polynomialVector (linearSubstitution A p) d • occupationKet d := by
    apply finite_occupation_expansion
    intro d hd
    have hdeg : d.degree ≠ q := by simpa [s] using hd
    simp only [polynomialVector_apply, (linearSubstitution_homogeneous A hp).coeff_eq_zero hdeg,
      mul_zero]
  rw [show (fun A : Matrix M M ℂ => polynomialVector (linearSubstitution A p)) =
    (fun A => ∑ d ∈ s, polynomialVector (linearSubstitution A p) d • occupationKet d) from funext hx]
  apply continuous_finsetSum
  intro d _
  have hc := (continuous_const (y := (occupationWeight d : ℂ))).mul
    (continuous_substitution_coefficient p d)
  convert! hc.smul (continuous_const (y := occupationKet d)) using 1
  funext A
  simp only [polynomialVector_apply]
  rfl

theorem continuous_secondQuantization_ket (d : Occupation M) :
    Continuous (fun U : Matrix.unitaryGroup M ℂ => secondQuantization U (occupationKet d)) := by
  let p : MvPolynomial M ℂ := monomial d (occupationWeight d : ℂ)⁻¹
  have hp : polynomialVector p = occupationKet d := by
    simp only [p, polynomialVector_monomial, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (occupationWeight_pos d).ne'), one_smul]
  have h0 : Continuous (fun A : Matrix M M ℂ => polynomialVector (linearSubstitution A p)) :=
    continuous_substitution_homogeneous (p := p) (q := d.degree)
      (isHomogeneous_monomial (occupationWeight d : ℂ)⁻¹ rfl)
  have h := h0.comp
    (continuous_subtype_val : Continuous (fun U : Matrix.unitaryGroup M ℂ => U.val))
  convert! h using 1
  funext U
  exact ((secondQuantization_polynomial U p).symm.trans
    (congrArg (secondQuantization U) hp)).symm

theorem continuous_passiveUnitary (n : ℕ) : Continuous (passiveUnitary n) := by
  have h : Continuous (passiveMatrix n) := by
    apply continuous_pi
    rintro (⟨s,i⟩ | ⟨s,i⟩) <;> apply continuous_pi <;> rintro (⟨r,j⟩ | ⟨r,j⟩) <;>
      simp only [passiveMatrix, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.zero_apply] <;> fun_prop
  exact (h.comp continuous_subtype_val).subtype_mk _

/-- Operator-norm continuity after a finite physical photon cutoff. There is
no assertion of operator-norm continuity of the full Fock representation. -/
theorem continuous_passiveAction_photonCutoff (n Q : ℕ) :
    Continuous (fun U : ModeUnitary n => (passiveAction n U).comp (physicalPhotonCutoff n Q)) := by
  let s := (Finsupp.finite_of_degree_le (σ := PhysicalModes n) Q).toFinset
  have hcut (x : PhysicalSpace n) : physicalPhotonCutoff n Q x =
      ∑ d ∈ s, x d • occupationKet d := by
    apply lp.ext
    funext d
    simp only [physicalPhotonCutoff, occupationProjection_apply, lp.coeFn_sum,
      Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, occupationKet_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    simp [s]
  have h (U : ModeUnitary n) : (passiveAction n U).comp (physicalPhotonCutoff n Q) =
      ∑ d ∈ s, InnerProductSpace.rankOne ℂ (passiveAction n U (occupationKet d)) (occupationKet d) := by
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, hcut, map_sum, map_smul,
      _root_.sum_apply, InnerProductSpace.rankOne_apply, occupationKet_inner_vector]
  simp_rw [h]
  apply continuous_finsetSum
  intro d _
  have hk := (continuous_secondQuantization_ket d).comp (continuous_passiveUnitary n)
  change Continuous (fun U : ModeUnitary n =>
    InnerProductSpace.rankOne ℂ (secondQuantization (passiveUnitary n U) (occupationKet d))
      (occupationKet d))
  simp only [InnerProductSpace.rankOne_def]
  exact (ContinuousLinearMap.smulRightL ℂ (PhysicalSpace n) (PhysicalSpace n)
    (innerSL ℂ (occupationKet d))).continuous.comp hk

end CVQKD.Invariant
