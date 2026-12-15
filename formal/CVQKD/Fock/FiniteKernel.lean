import CVQKD.Fock.Laplacian
import CVQKD.Fock.Gram
import CVQKD.Fock.KernelSeries
import CVQKD.Fock.FiniteCoherent

noncomputable section
open scoped ComplexConjugate BigOperators
open MvPolynomial Matrix
namespace CVQKD.Fock
variable {M : Type*} [Fintype M] [DecidableEq M]

private def identityOverlap (A : Matrix M M ℂ) (k : ℕ) : ℂ :=
  inner ℂ (polynomialVector (coupling (1 : Matrix M M ℂ) ^ k))
    (polynomialVector (coupling A ^ k))

private theorem identityOverlap_zero (A : Matrix M M ℂ) : identityOverlap A 0 = 1 := by
  simp only [identityOverlap, pow_zero, polynomialVector_one, occupationKet_inner, ite_true]

private theorem identityOverlap_one (A : Matrix M M ℂ) :
    identityOverlap A 1 = Matrix.trace A := by
  unfold identityOverlap
  rw [pow_one, pow_one]
  calc
    _ = inner ℂ (polynomialVector (coupling (1 : Matrix M M ℂ) * 1))
        (polynomialVector (coupling A)) := by rw [mul_one]
    _ = _ := by
      rw [coupling_one_adjoint, pairLaplacian_coupling, polynomialVector_one,
        occupationKet_inner_vector, polynomialVector_apply]
      simp

private theorem identityOverlap_recurrence (n k : ℕ) (A : Matrix M M ℂ)
    (T D : ℂ) (htrace : Matrix.trace A = n * T)
    (hquad : A * A = T • A - D • 1) (hcard : Fintype.card M = 2 * n) :
    identityOverlap A (k + 2) =
      (((k : ℂ) + 2) * (n + k + 1) * T) * identityOverlap A (k + 1) -
      (((k : ℂ) + 2) * (k + 1)^2 * (2*n + k) * D) * identityOverlap A k := by
  unfold identityOverlap
  rw [show coupling (1 : Matrix M M ℂ) ^ (k + 2) =
    coupling 1 * coupling 1 ^ (k + 1) by rw [← pow_succ']]
  rw [coupling_one_adjoint,
    pairLaplacian_coupling_pow_quadratic n k A T D htrace hquad,
    map_sub, map_smul, map_smul, inner_sub_right, inner_smul_right, inner_smul_right,
    coupling_one_adjoint_right, pairLaplacian_one_pow,
    map_smul, inner_smul_left, hcard]
  simp only [map_mul, map_add, map_one, map_natCast]
  push_cast
  ring

private theorem normalized_identityOverlap_kernelCoeff (n : ℕ) (A : Matrix M M ℂ)
    (T D : ℂ) (htrace : Matrix.trace A = n * T)
    (hquad : A * A = T • A - D • 1) (hcard : Fintype.card M = 2*n) (k : ℕ) :
    identityOverlap A k / (k.factorial : ℂ)^2 =
      FockKernelSeries.kernelCoeff n T D k := by
  apply FockKernelSeries.eq_kernelCoeff_of_recurrence n T D
    (fun l => identityOverlap A l / (l.factorial : ℂ)^2) ?_ ?_ ?_ k
  · simp [identityOverlap_zero]
  · simpa [identityOverlap_one] using htrace
  · intro l
    rw [identityOverlap_recurrence n l A T D htrace hquad hcard]
    have hf : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hl1 : (l : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
    have hl2 : (l : ℂ)+2 ≠ 0 := by exact_mod_cast (show l+2≠0 by omega)
    have hf1 : ((l+1).factorial : ℂ) = ((l:ℂ)+1) * (l.factorial:ℂ) := by
      simp [Nat.factorial_succ]
    have hf2 : ((l+2).factorial : ℂ) = ((l:ℂ)+2) * ((l:ℂ)+1) * (l.factorial:ℂ) := by
      rw [show l+2=(l+1)+1 by omega, Nat.factorial_succ]
      push_cast
      rw [hf1]
      ring
    rw [hf1, hf2]
    field_simp [hf, hl1, hl2]

/-- Exact finite-sector overlap in the physical occupation-number Hilbert space.
There is no matrix-ball, spectral-choice, or kernel assumption in this identity. -/
theorem coherentSector_inner_kernelCoeff (n k : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    inner ℂ (coherentSector n k A) (coherentSector n k B) =
      FockKernelSeries.kernelCoeff n (Matrix.trace (Aᴴ * B)) (Matrix.det (Aᴴ * B)) k := by
  rw [coherentSector_mixed_gram]
  calc
    _ = identityOverlap (copyMatrix n (Aᴴ * B)) k / (k.factorial : ℂ)^2 := by
      simp only [coherentSector, copyMatrix_one, inner_smul_left, inner_smul_right,
        map_inv₀, map_natCast, identityOverlap, div_eq_mul_inv]
      ring
    _ = _ := normalized_identityOverlap_kernelCoeff n (copyMatrix n (Aᴴ * B))
      (Matrix.trace (Aᴴ * B)) (Matrix.det (Aᴴ * B)) (trace_copyMatrix n _)
      (by simpa only [pow_two] using copyMatrix_quadratic n (Aᴴ * B))
      (by simp [Fintype.card_prod, Nat.mul_comm]) k

end CVQKD.Fock
