import CVQKD.Purification.ConjugateAction
import CVQKD.Invariant.ModeRegrouping

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

omit [DecidableEq M] [DecidableEq N] in
theorem substitution_fromBlocks_left (A : Matrix M M ℂ) (B : Matrix N N ℂ)
    (p : MvPolynomial M ℂ) :
    linearSubstitution (Matrix.fromBlocks A 0 0 B) (rename Sum.inl p) =
      rename Sum.inl (linearSubstitution A p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, hp, linearSubstitution_X, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      zero_smul, Finset.sum_const_zero, add_zero, map_sum, map_smul]

omit [DecidableEq M] [DecidableEq N] in
theorem substitution_fromBlocks_right (A : Matrix M M ℂ) (B : Matrix N N ℂ)
    (p : MvPolynomial N ℂ) :
    linearSubstitution (Matrix.fromBlocks A 0 0 B) (rename Sum.inr p) =
      rename Sum.inr (linearSubstitution B p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, hp, linearSubstitution_X, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_smul, Finset.sum_const_zero, zero_add, map_sum, map_smul]

def blockUnitary (U : Matrix.unitaryGroup M ℂ) (V : Matrix.unitaryGroup N ℂ) :
    Matrix.unitaryGroup (M ⊕ N) ℂ :=
  ⟨Matrix.fromBlocks U.val 0 0 V.val, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.fromBlocks U.val 0 0 V.val)ᴴ * Matrix.fromBlocks U.val 0 0 V.val = 1
    have hU : U.valᴴ * U.val = 1 := U.property.1
    have hV : V.valᴴ * V.val = 1 := V.property.1
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hU, hV,
      Matrix.fromBlocks_one]⟩

theorem secondQuantization_block_polynomials (U : Matrix.unitaryGroup M ℂ)
    (V : Matrix.unitaryGroup N ℂ) (p : MvPolynomial M ℂ) (q : MvPolynomial N ℂ) :
    secondQuantization (blockUnitary U V)
      (modeUnionTensorIsometry (polynomialVector p ⊗ₜ[ℂ] polynomialVector q)) =
        modeUnionTensorIsometry
          (secondQuantization U (polynomialVector p) ⊗ₜ[ℂ]
            secondQuantization V (polynomialVector q)) := by
  simp only [modeUnionTensorIsometry_polynomial, secondQuantization_polynomial]
  change polynomialVector (linearSubstitution (Matrix.fromBlocks U.val 0 0 V.val)
    (rename Sum.inl p * rename Sum.inr q)) = _
  rw [map_mul, substitution_fromBlocks_left, substitution_fromBlocks_right]

theorem secondQuantization_block_kets (U : Matrix.unitaryGroup M ℂ)
    (V : Matrix.unitaryGroup N ℂ) (a : Occupation M) (b : Occupation N) :
    secondQuantization (blockUnitary U V)
      (modeUnionTensorIsometry (occupationKet a ⊗ₜ[ℂ] occupationKet b)) =
        modeUnionTensorIsometry
          (secondQuantization U (occupationKet a) ⊗ₜ[ℂ] secondQuantization V (occupationKet b)) := by
  let p : MvPolynomial M ℂ := monomial a (occupationWeight a : ℂ)⁻¹
  let q : MvPolynomial N ℂ := monomial b (occupationWeight b : ℂ)⁻¹
  have hp : polynomialVector p = occupationKet a := by
    simp only [p, polynomialVector_monomial, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (occupationWeight_pos a).ne'), one_smul]
  have hq : polynomialVector q = occupationKet b := by
    simp only [q, polynomialVector_monomial, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (occupationWeight_pos b).ne'), one_smul]
  rw [← hp, ← hq]
  exact secondQuantization_block_polynomials U V p q

end CVQKD.Purification
