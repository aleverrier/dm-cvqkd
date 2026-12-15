import CVQKD.Resolution.SectorProjection

noncomputable section
open scoped BigOperators ComplexOrder
namespace CVQKD.Resolution
open CVQKD.Fock

theorem normalizedSector_norm_sq (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) (k : ℕ) :
    ‖normalizedSector n k A‖ ^ 2 =
      Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by
  rw [← normalizedCoherent_physicalProjection n hn A hA k]
  exact normalizedCoherent_degree_norm_sq n hn A hA k

theorem pairSectorProjection_normalizedCoherent_norm_sq (n : ℕ) (hn : 0 < n)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) (k : ℕ) :
    ‖pairSectorProjection n k (normalizedCoherent n A)‖ ^ 2 =
      Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by
  rw [pairSectorProjection_normalizedCoherent n hn A hA k]
  exact normalizedSector_norm_sq n hn A hA k

theorem pairCutoff_support (n K : ℕ) (u : PhysicalSpace n) (hu : u ∈ pairCutoff n K)
    (d : Occupation (PhysicalModes n)) (hd : 2 * K < d.degree) : u d = 0 := by
  obtain ⟨v, hv, hsum⟩ := pairCutoff_decomposition n K u hu
  rw [← hsum]
  simp only [lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k ≤ K := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  exact pairSector_support n k (v k) (hv k) d (by omega)

theorem normalizedCutoff_norm_sq (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) (K : ℕ) :
    ‖normalizedCutoff n K A‖ ^ 2 =
      ∑ k ∈ Finset.range (K + 1),
        Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (inner ℂ (normalizedCutoff n K A)
    (∑ k ∈ Finset.range (K + 1), normalizedSector n k A)).re = _
  rw [inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [normalizedCutoff_inner_sector n K k A
    (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)
    _ (normalizedSector_mem_pairSector n k A)]
  change RCLike.re (inner ℂ (normalizedSector n k A) (normalizedSector n k A)) = _
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact normalizedSector_norm_sq n hn A hA k

theorem pairCutoffProjection_normalizedCoherent_norm_sq (n : ℕ) (hn : 0 < n)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) (K : ℕ) :
    ‖pairCutoffProjection n K (normalizedCoherent n A)‖ ^ 2 =
      ∑ k ∈ Finset.range (K + 1),
        Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by
  rw [pairCutoffProjection_normalizedCoherent n hn A hA K]
  exact normalizedCutoff_norm_sq n hn A hA K

end CVQKD.Resolution
