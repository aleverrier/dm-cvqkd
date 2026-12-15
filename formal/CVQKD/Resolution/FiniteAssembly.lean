import CVQKD.Resolution.SectorProjection
import CVQKD.Resolution.Integrability

/- Finite algebraic assembly from the displayed sector identity. FiniteResolution
supplies that identity by the proved reproducing and Fourier-extraction theorems. -/
noncomputable section
open scoped BigOperators ComplexOrder CVQKD.Resolution ComplexConjugate
open MeasureTheory
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem inner_normalizedCutoff_sector (n K k : ℕ) (A : ParameterMatrix)
    (hk : k ≤ K) (u : PhysicalSpace n) (hu : u ∈ pairSector n k) :
    inner ℂ u (normalizedCutoff n K A) = inner ℂ u (normalizedSector n k A) := by
  simpa only [inner_conj_symm] using congrArg conj
    (normalizedCutoff_inner_sector n K k A hk u hu)

private theorem cutoffMatrixElement_decomposition (n K : ℕ)
    (u v : ℕ → PhysicalSpace n) (hu : ∀ k, u k ∈ pairSector n k)
    (hv : ∀ k, v k ∈ pairSector n k) (A : ParameterMatrix) :
    inner ℂ (∑ k ∈ Finset.range (K + 1), u k) (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) (∑ l ∈ Finset.range (K + 1), v l) =
    ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
      sectorMatrixElement n k l (u k) (v l) A := by
  rw [sum_inner, inner_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [inner_normalizedCutoff_sector n K k A
    (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) _ (hu k),
    normalizedCutoff_inner_sector n K l A
    (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hl) _ (hv l)]
  rfl

/-- Finite assembly with the exact sector identity as an explicit premise. -/
theorem finiteProjectedResolution_of_sectorIntegral (n : ℕ) (hn : 4 ≤ n)
    (hsector : ∀ (k l : ℕ) (u v : PhysicalSpace n),
      u ∈ pairSector n k → v ∈ pairSector n l →
        (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) =
          if k = l then inner ℂ u v else 0)
    (K : ℕ) (u v : PhysicalSpace n) (hu : u ∈ pairCutoff n K) (hv : v ∈ pairCutoff n K) :
    Integrable (fun A => inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v) (manuscriptMeasure n) ∧
    (∫ A, inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v ∂manuscriptMeasure n) = inner ℂ u v := by
  classical
  obtain ⟨uk, huk, hus⟩ := pairCutoff_decomposition n K u hu
  obtain ⟨vl, hvl, hvs⟩ := pairCutoff_decomposition n K v hv
  rw [← hus, ← hvs]
  simp_rw [cutoffMatrixElement_decomposition n K uk vl huk hvl]
  have hi (k l : ℕ) : Integrable (sectorMatrixElement n k l (uk k) (vl l))
      (manuscriptMeasure n) := integrable_sectorMatrixElement hn k l _ _
  have his (k : ℕ) : Integrable
      (fun A => ∑ l ∈ Finset.range (K + 1), sectorMatrixElement n k l (uk k) (vl l) A)
      (manuscriptMeasure n) := integrable_finsetSum _ (fun l _ => hi k l)
  refine ⟨integrable_finsetSum _ (fun k _ => his k), ?_⟩
  rw [integral_finsetSum _ (fun k _ => his k)]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ l)]
  simp_rw [hsector _ _ _ _ (huk _) (hvl _)]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro k hk
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro l _
  split_ifs with hkl
  · rfl
  · exact (pairSector_inner_eq_zero hkl _ _ (huk k) (hvl l)).symm

#print axioms finiteProjectedResolution_of_sectorIntegral
end CVQKD.Resolution
