import CVQKD.Invariant.Definitions

noncomputable section
open scoped BigOperators ComplexConjugate
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

variable {M : Type*} [Fintype M] [DecidableEq M]

omit [Fintype M] in
theorem polynomialVector_injective :
    Function.Injective (polynomialVector : MvPolynomial M ℂ →ₗ[ℂ] Space M) := by
  intro p q h
  ext d
  have hd := congrArg (fun v : Space M => v d) h
  simp only [polynomialVector_apply] at hd
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (occupationWeight_pos d).ne') hd

omit [Fintype M] in
theorem polynomialVector_denseRange :
    DenseRange (polynomialVector : MvPolynomial M ℂ →ₗ[ℂ] Space M) := by
  change Dense (LinearMap.range (polynomialVector (M := M)) : Set (Space M))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have h : Submodule.span ℂ (Set.range (occupationBasis (ι := Occupation M))) ≤
      LinearMap.range (polynomialVector (M := M)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl⟩
    refine ⟨monomial d (occupationWeight d : ℂ)⁻¹, ?_⟩
    rw [polynomialVector_monomial, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (occupationWeight_pos d).ne'), one_smul]
    exact (occupationBasis (ι := Occupation M)).repr_symm_single d
  exact top_unique ((occupationBasis (ι := Occupation M)).dense_span ▸
    Submodule.topologicalClosure_mono h)

@[simp] theorem linearSubstitution_one :
    linearSubstitution (1 : Matrix M M ℂ) = AlgHom.id ℂ (MvPolynomial M ℂ) := by
  ext i : 1
  simp [linearSubstitution_X, Matrix.one_apply, ite_smul]

omit [DecidableEq M] in
theorem linearSubstitution_mul (A B : Matrix M M ℂ) :
    linearSubstitution (A * B) = (linearSubstitution A).comp (linearSubstitution B) := by
  ext i : 1
  simp only [AlgHom.comp_apply, linearSubstitution_X, map_sum, map_smul,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

omit [DecidableEq M] in
/-- The transpose is literal: this is the ket convention, not an argument pullback by A. -/
theorem eval_linearSubstitution (A : Matrix M M ℂ) (x : M → ℂ)
    (p : MvPolynomial M ℂ) :
    eval x (linearSubstitution A p) = eval (A.transpose.mulVec x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [hp, linearSubstitution_X, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

theorem unitary_substitution_inner (U : Matrix.unitaryGroup M ℂ)
    (p q : MvPolynomial M ℂ) :
    inner ℂ (polynomialVector (linearSubstitution U p))
      (polynomialVector (linearSubstitution U q)) =
      inner ℂ (polynomialVector p) (polynomialVector q) := by
  rw [polynomialVector_linearSubstitution_adjoint]
  have h : linearSubstitution (U : Matrix M M ℂ)ᴴ
      (linearSubstitution U q) = q := by
    rw [← AlgHom.comp_apply, ← linearSubstitution_mul]
    have hu : (U : Matrix M M ℂ)ᴴ * U = 1 := U.property.1
    rw [hu, linearSubstitution_one, AlgHom.id_apply]
  rw [h]

theorem unitary_substitution_norm (U : Matrix.unitaryGroup M ℂ)
    (p : MvPolynomial M ℂ) :
    ‖polynomialVector (linearSubstitution U p)‖ = ‖polynomialVector p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    unitary_substitution_inner]

def secondQuantization (U : Matrix.unitaryGroup M ℂ) : Space M →L[ℂ] Space M :=
  (polynomialVector.comp (linearSubstitution U).toLinearMap).extendOfNorm polynomialVector

@[simp] theorem secondQuantization_polynomial (U : Matrix.unitaryGroup M ℂ)
    (p : MvPolynomial M ℂ) :
    secondQuantization U (polynomialVector p) = polynomialVector (linearSubstitution U p) := by
  apply LinearMap.extendOfNorm_eq polynomialVector_denseRange
  exact ⟨1, fun q => by simpa using (unitary_substitution_norm U q).le⟩

@[simp] theorem secondQuantization_one :
    secondQuantization (1 : Matrix.unitaryGroup M ℂ) = ContinuousLinearMap.id ℂ (Space M) := by
  ext x : 1
  refine (polynomialVector_denseRange (M := M)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  simp

theorem secondQuantization_mul (U V : Matrix.unitaryGroup M ℂ) :
    secondQuantization (U * V) = (secondQuantization U).comp (secondQuantization V) := by
  ext x : 1
  refine (polynomialVector_denseRange (M := M)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  simp [linearSubstitution_mul]

theorem secondQuantization_inner (U : Matrix.unitaryGroup M ℂ) (x y : Space M) :
    inner ℂ (secondQuantization U x) (secondQuantization U y) = inner ℂ x y := by
  refine (polynomialVector_denseRange (M := M)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  refine (polynomialVector_denseRange (M := M)).induction_on y
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro q
  simpa only [secondQuantization_polynomial] using unitary_substitution_inner U p q

/-- The action on the entire physical occupation Hilbert space is a linear isometric equivalence. -/
def secondQuantizationEquiv (U : Matrix.unitaryGroup M ℂ) : Space M ≃ₗᵢ[ℂ] Space M where
  toLinearEquiv :=
    { (secondQuantization U).toLinearMap with
      invFun := secondQuantization U⁻¹
      left_inv := fun x => by
        have h := congrArg (fun A : Space M →L[ℂ] Space M => A x)
          (secondQuantization_mul U⁻¹ U).symm
        simpa using h
      right_inv := fun x => by
        have h := congrArg (fun A : Space M →L[ℂ] Space M => A x)
          (secondQuantization_mul U U⁻¹).symm
        simpa using h }
  norm_map' := fun x => by
    change ‖secondQuantization U x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      secondQuantization_inner]

end CVQKD.Invariant
