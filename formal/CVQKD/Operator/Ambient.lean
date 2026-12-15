import CVQKD.Operator.Phase
import CVQKD.Operator.Domain
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem normalizedSector_norm_le_one (n : ℕ) (hn : 0 < n) (k : ℕ)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) : ‖normalizedSector n k A‖ ≤ 1 := by
  rw [← pairSectorProjection_normalizedCoherent n hn A hA k,
    ← normalizedCoherent_norm n hn A hA]
  exact (pairSector n k).norm_starProjection_apply_le _

theorem normalizedCutoff_norm_le_one (n : ℕ) (hn : 0 < n) (K : ℕ)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) : ‖normalizedCutoff n K A‖ ≤ 1 := by
  rw [← pairCutoffProjection_normalizedCoherent n hn A hA K,
    ← normalizedCoherent_norm n hn A hA]
  exact (pairCutoff n K).norm_starProjection_apply_le _

theorem tendsto_normalizedCutoff (n : ℕ) (hn : 0 < n)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    Tendsto (fun K => normalizedCutoff n K A) atTop (𝓝 (normalizedCoherent n A)) := by
  have h := (normalizedCoherent_phase_series n hn A hA 1 (by simp)).tendsto_sum_nat
  have hc := h.comp (tendsto_add_atTop_nat 1)
  simpa only [one_pow, one_smul, coherentPrefactor, normalizedSector,
    normalizedCutoff, Function.comp_def] using hc

theorem inner_sector_normalizedCoherent (n : ℕ) (hn : 0 < n) (k : ℕ)
    (u : PhysicalSpace n) (hu : u ∈ pairSector n k)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    inner ℂ u (normalizedCoherent n A) = inner ℂ u (normalizedSector n k A) := by
  have h := (pairSector n k).inner_starProjection_left_eq_right u (normalizedCoherent n A)
  rw [(pairSector n k).starProjection_eq_self_iff.mpr hu] at h
  exact h.trans (congrArg (inner ℂ u) (pairSectorProjection_normalizedCoherent n hn A hA k))

theorem integral_sector_cutoff_orthogonal_eq_zero (n : ℕ) (hn : 4 ≤ n)
    (k N : ℕ) (η : ℝ) (u v : PhysicalSpace n) (hv : v ∈ (pairSector n k)ᗮ) :
    (∫ A, inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedCutoff n N A) v
      ∂truncatedMeasure n η) = 0 := by
  classical
  have hf (j : ℕ) : Integrable (sectorMatrixElement n k j u v) (truncatedMeasure n η) :=
    (integrable_sectorMatrixElement hn k j u v).restrict
  simp_rw [normalizedCutoff, sum_inner, Finset.mul_sum]
  change (∫ A, ∑ j ∈ Finset.range (N + 1), sectorMatrixElement n k j u v A
    ∂truncatedMeasure n η) = 0
  rw [integral_finsetSum _ (fun j _ => hf j)]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : k = j
  · subst j
    have hz (A : ParameterMatrix) : inner ℂ (normalizedSector n k A) v = 0 :=
      (Submodule.mem_orthogonal _ _).mp hv _ (normalizedSector_mem_pairSector n k A)
    simp only [sectorMatrixElement, hz, mul_zero, integral_zero]
  · exact integral_truncated_sectorMatrixElement_eq_zero n k j η hj u v

/-- General ambient orthogonality follows by a dominated limit of the actual
finite coherent projections; no full weak resolution or density premise is used. -/
theorem integral_coherent_sector_orthogonal_eq_zero (n : ℕ) (hn : 4 ≤ n)
    (k : ℕ) (η : ℝ) (hη : η < 1) (u v : PhysicalSpace n)
    (hu : u ∈ pairSector n k) (hv : v ∈ (pairSector n k)ᗮ) :
    (∫ A, inner ℂ u (normalizedCoherent n A) * inner ℂ (normalizedCoherent n A) v
      ∂truncatedMeasure n η) = 0 := by
  have hn0 : 0 < n := by omega
  let μ := truncatedMeasure n η
  let F : ℕ → ParameterMatrix → ℂ := fun N A =>
    inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedCutoff n N A) v
  have : IsFiniteMeasure μ := isFiniteMeasure_truncatedMeasure n hη
  have hm (N : ℕ) : AEStronglyMeasurable (F N) μ := by
    have hc : Continuous (fun A : ParameterMatrix => normalizedCutoff n N A) := by
      unfold normalizedCutoff
      fun_prop
    exact ((continuous_const.inner (continuous_normalizedSector n k)).mul
      (hc.inner continuous_const)).aestronglyMeasurable
  have hb (N : ℕ) : ∀ᵐ A ∂μ, ‖F N A‖ ≤ ‖u‖ * ‖v‖ := by
    filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
    dsimp only [F]
    calc
      _ ≤ (‖u‖ * ‖normalizedSector n k A‖) * (‖normalizedCutoff n N A‖ * ‖v‖) := by
        rw [norm_mul]
        exact mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (‖u‖ * 1) * (1 * ‖v‖) := by
        gcongr
        · exact normalizedSector_norm_le_one n hn0 k A hA
        · exact normalizedCutoff_norm_le_one n hn0 N A hA
      _ = ‖u‖ * ‖v‖ := by ring
  have hl : ∀ᵐ A ∂μ, Tendsto (fun N => F N A) atTop
      (𝓝 (inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedCoherent n A) v)) := by
    filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
    exact tendsto_const_nhds.mul ((tendsto_normalizedCutoff n hn0 A hA).inner tendsto_const_nhds)
  have ht := tendsto_integral_of_dominated_convergence (fun _ => ‖u‖ * ‖v‖)
    hm (integrable_const _) hb hl
  have hz (N : ℕ) : (∫ A, F N A ∂μ) = 0 :=
    integral_sector_cutoff_orthogonal_eq_zero n hn k N η u v hv
  have hi : (∫ A, inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedCoherent n A) v
      ∂μ) = 0 := by
    simp_rw [hz] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
  rw [inner_sector_normalizedCoherent n hn0 k u hu A hA]

end CVQKD.Operator
