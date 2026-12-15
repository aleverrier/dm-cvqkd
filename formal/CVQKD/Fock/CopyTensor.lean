import CVQKD.Fock.FiniteCoherent
import CVQKD.Fock.Tensor
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators ComplexConjugate TensorProduct
open MvPolynomial Matrix

namespace CVQKD.Fock

variable {M N : Type*}

/-- Forward relabelling of physical modes, implemented as an occupation-coordinate isometry. -/
def modeRename (e : M ≃ N) : Space M ≃ₗᵢ[ℂ] Space N :=
  occupationReindex (Finsupp.equivCongrLeft e.symm)

theorem occupationWeight_equivMapDomain (e : M ≃ N) (d : Occupation M) :
    occupationWeight (Finsupp.equivMapDomain e d) = occupationWeight d := by
  simp [occupationWeight, occupationFactorial, Finsupp.prod_equivMapDomain]

variable [DecidableEq M] [DecidableEq N]

@[simp] theorem modeRename_ket (e : M ≃ N) (d : Occupation M) :
    modeRename e (occupationKet d) = occupationKet (Finsupp.equivMapDomain e d) := by
  apply lp.ext
  funext a
  simp only [modeRename, occupationReindex_apply, occupationKet_apply,
    Finsupp.equivCongrLeft_apply]
  have h : Finsupp.equivMapDomain e.symm a = d ↔ a = Finsupp.equivMapDomain e d :=
    (Finsupp.equivCongrLeft e).symm_apply_eq
  simp only [h]

theorem factorial_inv_mul_choose (k j : ℕ) (hj : j ≤ k) :
    (k.factorial : ℂ)⁻¹ * (k.choose j : ℂ) =
      (j.factorial : ℂ)⁻¹ * ((k - j).factorial : ℂ)⁻¹ := by
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkj0 : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : (k.choose j : ℂ) * j.factorial * (k - j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  field_simp
  linear_combination hc

theorem modeRename_polynomial (e : M ≃ N) (p : MvPolynomial M ℂ) :
    modeRename e (polynomialVector p) = polynomialVector (rename e p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial d a =>
    rw [polynomialVector_monomial, map_smul, modeRename_ket,
      rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain,
      polynomialVector_monomial, occupationWeight_equivMapDomain]

/-- Split the physical sites and then regroup the left and right banks of each group. -/
def splitModes (n m : ℕ) : PhysicalModes (n + m) ≃ PhysicalModes n ⊕ PhysicalModes m :=
  let e : Fin (n + m) × Fin 2 ≃ (Fin n × Fin 2) ⊕ (Fin m × Fin 2) :=
    (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))).trans
      (Equiv.sumProdDistrib (Fin n) (Fin m) (Fin 2))
  (Equiv.sumCongr e e).trans
    (Equiv.sumSumSumComm (Fin n × Fin 2) (Fin m × Fin 2)
      (Fin n × Fin 2) (Fin m × Fin 2))

@[simp] theorem splitModes_left_first (n m : ℕ) (r : Fin n) (i : Fin 2) :
    splitModes n m (Sum.inl (Fin.castAdd m r, i)) = Sum.inl (Sum.inl (r, i)) := by
  simp [splitModes, Equiv.sumSumSumComm]

@[simp] theorem splitModes_right_first (n m : ℕ) (r : Fin n) (i : Fin 2) :
    splitModes n m (Sum.inr (Fin.castAdd m r, i)) = Sum.inl (Sum.inr (r, i)) := by
  simp [splitModes, Equiv.sumSumSumComm]

@[simp] theorem splitModes_left_second (n m : ℕ) (r : Fin m) (i : Fin 2) :
    splitModes n m (Sum.inl (Fin.natAdd n r, i)) = Sum.inr (Sum.inl (r, i)) := by
  simp [splitModes, Equiv.sumSumSumComm]

@[simp] theorem splitModes_right_second (n m : ℕ) (r : Fin m) (i : Fin 2) :
    splitModes n m (Sum.inr (Fin.natAdd n r, i)) = Sum.inr (Sum.inr (r, i)) := by
  simp [splitModes, Equiv.sumSumSumComm]

theorem pairPolynomial_split (n m : ℕ) (i j : Fin 2) :
    rename (splitModes n m) (pairPolynomial (n + m) i j) =
      rename Sum.inl (pairPolynomial n i j) + rename Sum.inr (pairPolynomial m i j) := by
  simp only [pairPolynomial, map_sum, map_mul, rename_X]
  rw [Fin.sum_univ_add]
  simp only [splitModes_left_first, splitModes_right_first,
    splitModes_left_second, splitModes_right_second]

theorem coupling_copyMatrix_split (n m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    rename (splitModes n m) (coupling (copyMatrix (n + m) A)) =
      rename Sum.inl (coupling (copyMatrix n A)) +
        rename Sum.inr (coupling (copyMatrix m A)) := by
  simp only [coupling_copyMatrix, map_sum, map_smul, pairPolynomial_split,
    smul_add, Finset.sum_add_distrib]

/-- Binomial convolution with the exact exponential factorial coefficients. -/
theorem polynomialVector_divided_add_pow {ι : Type*} [DecidableEq ι]
    (p q : MvPolynomial ι ℂ) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ • polynomialVector ((p + q) ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        ((j.factorial : ℂ)⁻¹ * ((k - j).factorial : ℂ)⁻¹) •
          polynomialVector (p ^ j * q ^ (k - j)) := by
  rw [add_pow, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← MvPolynomial.C_eq_coe_nat, mul_comm _ (C (k.choose j : ℂ)),
    ← smul_eq_C_mul, map_smul, smul_smul, factorial_inv_mul_choose k j hjk]

/-- Exact finite convolution after the explicit physical-mode regrouping. -/
theorem coherentSector_copy_split (n m k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    modeRename (splitModes n m) (coherentSector (n + m) k A) =
      ∑ j ∈ Finset.range (k + 1),
        modeUnionTensorIsometry (coherentSector n j A ⊗ₜ[ℂ] coherentSector m (k - j) A) := by
  simp only [coherentSector, map_smul, modeRename_polynomial,
    map_pow, coupling_copyMatrix_split]
  rw [polynomialVector_divided_add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [TensorProduct.smul_tmul_smul, map_smul, modeUnionTensorIsometry_polynomial,
    map_pow, map_pow]

end CVQKD.Fock
