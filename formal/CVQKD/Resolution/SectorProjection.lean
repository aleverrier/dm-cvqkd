import CVQKD.Resolution.Sectors
import Mathlib.Data.Nat.Choose.Multinomial

noncomputable section
open scoped BigOperators ComplexOrder
open MvPolynomial

namespace CVQKD.Resolution
open CVQKD.Fock

theorem coherentSector_mem_pairSector (n k : ℕ) (A : ParameterMatrix) :
    coherentSector n k A ∈ pairSector n k := by
  classical
  unfold coherentSector
  apply Submodule.smul_mem
  rw [coupling_copyMatrix]
  have hsum : (∑ i, ∑ j, A i j • pairPolynomial n i j) =
      ∑ ij : Fin 2 × Fin 2, A ij.1 ij.2 • pairPolynomial n ij.1 ij.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hsum]
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  apply Submodule.sum_mem
  intro m hm
  have hmk : ∑ ij : Fin 2 × Fin 2, m ij = k := (Finset.mem_piAntidiag.mp hm).1
  have heq : polynomialVector
      ((Nat.multinomial Finset.univ m : MvPolynomial (PhysicalModes n) ℂ) *
        ∏ ij : Fin 2 × Fin 2, (A ij.1 ij.2 • pairPolynomial n ij.1 ij.2) ^ m ij) =
      ((Nat.multinomial Finset.univ m : ℂ) * ∏ ij : Fin 2 × Fin 2, A ij.1 ij.2 ^ m ij) •
        pairMonomial n m := by
    simp only [smul_pow, Finset.prod_smul, ← C_eq_coe_nat, ← smul_eq_C_mul,
      map_smul, smul_smul, pairMonomial]
  rw [heq]
  exact Submodule.smul_mem _ _ (pairMonomial_mem_pairSector n k m hmk)

theorem normalizedSector_mem_pairSector (n k : ℕ) (A : ParameterMatrix) :
    normalizedSector n k A ∈ pairSector n k := by
  unfold normalizedSector
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact Submodule.smul_mem _ _ (coherentSector_mem_pairSector n k A)

theorem physicalProjection_eq_self_of_mem_pairSector (n k : ℕ) (u : PhysicalSpace n)
    (hu : u ∈ pairSector n k) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k) u = u := by
  ext d
  rw [occupationProjection_apply]
  split_ifs with hd
  · rfl
  · exact (pairSector_support n k u hu d hd).symm

theorem normalizedCoherent_physicalProjection (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) (k : ℕ) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k)
      (normalizedCoherent n A) = normalizedSector n k A := by
  rw [normalizedCoherent, ContinuousLinearMap.map_smul_of_tower,
    unnormalizedCoherent_degree n hn A hA k]
  rfl

def pairSectorProjection (n k : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  (pairSector n k).starProjection

theorem pairSectorProjection_normalizedCoherent (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) (k : ℕ) :
    pairSectorProjection n k (normalizedCoherent n A) = normalizedSector n k A := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (normalizedSector_mem_pairSector n k A)
  intro w hw
  rw [inner_sub_left]
  rw [← normalizedCoherent_physicalProjection n hn A hA k,
    occupationProjection_selfAdjoint, physicalProjection_eq_self_of_mem_pairSector n k w hw]
  exact sub_self _

theorem pairSector_le_pairCutoff (n K k : ℕ) (hk : k ≤ K) :
    pairSector n k ≤ pairCutoff n K :=
  le_iSup_of_le k (le_iSup_of_le hk le_rfl)

theorem pairCutoff_decomposition (n K : ℕ) (u : PhysicalSpace n)
    (hu : u ∈ pairCutoff n K) :
    ∃ v : ℕ → PhysicalSpace n, (∀ k, v k ∈ pairSector n k) ∧
      (∑ k ∈ Finset.range (K + 1), v k) = u := by
  have hu' : u ∈ ⨆ k ∈ Finset.range (K + 1), pairSector n k := by
    simpa only [pairCutoff, Finset.mem_range, Nat.lt_succ_iff] using hu
  obtain ⟨v, hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (pairSector n) u).mp hu'
  exact ⟨fun k => v k, fun k => (v k).property, hv⟩

theorem normalizedCutoff_mem_pairCutoff (n K : ℕ) (A : ParameterMatrix) :
    normalizedCutoff n K A ∈ pairCutoff n K := by
  apply Submodule.sum_mem
  intro k hk
  exact pairSector_le_pairCutoff n K k (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)
    (normalizedSector_mem_pairSector n k A)

theorem normalizedCutoff_inner_sector (n K k : ℕ) (A : ParameterMatrix)
    (hk : k ≤ K) (u : PhysicalSpace n) (hu : u ∈ pairSector n k) :
    inner ℂ (normalizedCutoff n K A) u = inner ℂ (normalizedSector n k A) u := by
  classical
  rw [normalizedCutoff, sum_inner]
  apply Finset.sum_eq_single k
  · intro l _ hl
    exact pairSector_inner_eq_zero hl _ _ (normalizedSector_mem_pairSector n l A) hu
  · intro h
    exact (h (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)).elim

def pairCutoffProjection (n K : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  (pairCutoff n K).starProjection

theorem pairCutoffProjection_normalizedCoherent (n : ℕ) (hn : 0 < n)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) (K : ℕ) :
    pairCutoffProjection n K (normalizedCoherent n A) = normalizedCutoff n K A := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (normalizedCutoff_mem_pairCutoff n K A)
  intro w hw
  obtain ⟨v, hv, hsum⟩ := pairCutoff_decomposition n K w hw
  rw [← hsum, inner_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [inner_sub_left, normalizedCutoff_inner_sector n K k A
    (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) _ (hv k),
    ← normalizedCoherent_physicalProjection n hn A hA k,
    occupationProjection_selfAdjoint, physicalProjection_eq_self_of_mem_pairSector n k _ (hv k),
    sub_self]

end CVQKD.Resolution
