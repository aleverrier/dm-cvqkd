import CVQKD.Invariant.PolynomialGeneration
import CVQKD.Invariant.FixedSectors

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

theorem sector_vector_projection (n q : ℕ) (x : PhysicalSpace n)
    (hx : x ∈ physicalPhotonSector n q) (P : ℕ → Prop) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => P d.degree) x =
      if P q then x else 0 := by
  apply lp.ext
  funext d
  rw [occupationProjection_apply]
  by_cases hd : d.degree = q
  · split_ifs <;> simp_all
  · have hz : x d = 0 := hx d hd
    split_ifs <;> simp_all

theorem polynomialVector_pairEmbedding_expansion (n : ℕ) (q : MvPolynomial PairIndex ℂ) :
    polynomialVector (pairEmbedding n q) = ∑ d ∈ q.support,
      coeff d q • pairMonomial n (Finsupp.equivFunOnFinite d) := by
  conv_lhs => enter [2, 2]; rw [← support_sum_monomial_coeff q]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hm : monomial d (coeff d q) = coeff d q • monomial d (1 : ℂ) := by
    ext e
    simp [coeff_monomial, smul_eq_mul]
  rw [hm, map_smul, map_smul]
  congr 1
  have h := pairEmbedding_monomial n (Finsupp.equivFunOnFinite d)
  simpa only [Equiv.symm_apply_apply, pairMonomial] using congrArg polynomialVector h

theorem pairMonomial_photon_projection (n : ℕ) (m : PairMultiplicity) (P : ℕ → Prop) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => P d.degree)
      (pairMonomial n m) = if P (2 * ∑ ij, m ij) then pairMonomial n m else 0 :=
  sector_vector_projection n (2 * ∑ ij, m ij) (pairMonomial n m)
    (pairSector_le_physicalDegree n _ (pairMonomial_mem_pairSector n _ m rfl)) P

/-- Complete even-degree fixed-space identification, with no stable-degree bound. -/
theorem invariantSector_even (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    invariantSector n (2 * k) = pairSector n k := by
  apply le_antisymm ?_ (pairSector_le_invariantSector n k)
  intro x hx
  obtain ⟨p, hp⟩ := finitePhotonCutoff_has_polynomial n (2 * k) x
    (physicalPhotonSector_mem_cutoff n (2 * k) x hx.2)
  have hfixed := (polynomialVector_fixed_iff n p).mp (hp.symm ▸ hx.1)
  have hexp : x = ∑ d ∈ (pairRetraction n p).support,
      coeff d (pairRetraction n p) • pairMonomial n (Finsupp.equivFunOnFinite d) := by
    exact hp.symm.trans ((congrArg polynomialVector
      (fixed_polynomial_generated n hn p hfixed)).trans
      (polynomialVector_pairEmbedding_expansion n (pairRetraction n p)))
  have hproj := sector_vector_projection n (2 * k) x hx.2 (fun q => q = 2 * k)
  simp only [if_true] at hproj
  rw [← hproj, hexp, map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [map_smul, pairMonomial_photon_projection n (Finsupp.equivFunOnFinite d) (fun q => q = 2 * k)]
  split_ifs with hdegree
  · apply Submodule.smul_mem
    apply pairMonomial_mem_pairSector
    omega
  · simp

/-- Every invariant vector in the actual total photon cutoff is in the actual pair cutoff. -/
theorem fixed_vector_mem_pairCutoff (n : ℕ) (hn : 2 ≤ n) (K : ℕ) (x : PhysicalSpace n)
    (hfixed : ∀ U : ModeUnitary n, passiveAction n U x = x)
    (hcut : physicalPhotonCutoff n (2 * K) x = x) : x ∈ pairCutoff n K := by
  obtain ⟨p, hp⟩ := finitePhotonCutoff_has_polynomial n (2 * K) x hcut
  have hpfix := (polynomialVector_fixed_iff n p).mp
    (hp.symm ▸ (mem_fixedSpace n x).mpr hfixed)
  have hexp : x = ∑ d ∈ (pairRetraction n p).support,
      coeff d (pairRetraction n p) • pairMonomial n (Finsupp.equivFunOnFinite d) := by
    exact hp.symm.trans ((congrArg polynomialVector
      (fixed_polynomial_generated n hn p hpfix)).trans
      (polynomialVector_pairEmbedding_expansion n (pairRetraction n p)))
  rw [← hcut, hexp, map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [map_smul]
  change coeff d (pairRetraction n p) •
    occupationProjection (fun e : Occupation (PhysicalModes n) => e.degree ≤ 2 * K)
      (pairMonomial n (Finsupp.equivFunOnFinite d)) ∈ pairCutoff n K
  rw [pairMonomial_photon_projection n (Finsupp.equivFunOnFinite d) (fun q => q ≤ 2 * K)]
  split_ifs with hdegree
  · apply Submodule.smul_mem
    exact pairSector_le_pairCutoff n K _ (by omega)
      (pairMonomial_mem_pairSector n _ _ rfl)
  · simp

/-- Exact cutoff equality; photon cutoff 2K and pair cutoff K remain different definitions. -/
theorem invariantCutoff_eq_pairCutoff (n : ℕ) (hn : 2 ≤ n) (K : ℕ) :
    invariantCutoff n (2 * K) = pairCutoff n K := by
  apply le_antisymm
  · intro x hx
    apply fixed_vector_mem_pairCutoff n hn K x ((mem_fixedSpace n x).mp hx.1)
    have hc := hx.2
    change physicalPhotonCutoff n (2 * K) x - x = 0 at hc
    exact sub_eq_zero.mp hc
  · simp only [pairCutoff, iSup_le_iff]
    intro k hk x hx
    refine ⟨pairSector_le_fixedSpace n k hx, ?_⟩
    change physicalPhotonCutoff n (2 * K) x - x = 0
    rw [sub_eq_zero]
    exact (sector_vector_projection n (2 * k) x (pairSector_le_physicalDegree n k hx)
      (fun q => q ≤ 2 * K)).trans (if_pos (by omega))

end CVQKD.Invariant
