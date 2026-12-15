import CVQKD.Resolution.SectorSpan
import CVQKD.Resolution.WeightedMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

/-- Finite-sector amplitudes are globally holomorphic coordinate polynomials. -/
@[fun_prop] theorem differentiable_sectorAmplitude (n k : ℕ) (u : PhysicalSpace n) :
    Differentiable ℂ (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A)) := by
  simp_rw [coherentSector_finite_expansion, inner_smul_right, inner_sum, inner_smul_right]
  fun_prop

@[fun_prop] theorem continuous_sectorAmplitude (n k : ℕ) (u : PhysicalSpace n) :
    Continuous (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A)) :=
  (differentiable_sectorAmplitude n k u).continuous

theorem measurable_sectorAmplitude (n k : ℕ) (u : PhysicalSpace n) :
    Measurable (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A)) :=
  (continuous_sectorAmplitude n k u).measurable

/-- A concrete bounded-domain consequence, independent of kernel reproduction. -/
theorem sectorAmplitude_bounded (n k : ℕ) (u : PhysicalSpace n) :
    ∃ C : ℝ, ∀ A ∈ matrixBall, ‖inner ℂ u (coherentSector n k A)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ParameterMatrix) 1).image
    (continuous_sectorAmplitude n k u)).isBounded.exists_norm_le
  exact ⟨C, fun A hA => hC _ (mem_image_of_mem _ (matrixBall_subset_closedBall hA))⟩

theorem integrableOn_weighted_sectorAmplitude (m n k : ℕ) (u : PhysicalSpace n) :
    IntegrableOn (fun A : ParameterMatrix => normalizingDeterminant A ^ m •
      inner ℂ u (coherentSector n k A)) matrixBall volume := by
  have hc := (continuous_normalizingDeterminant.pow m).smul (continuous_sectorAmplitude n k u)
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ParameterMatrix) 1)).mono_set matrixBall_subset_closedBall

theorem integrable_sectorAmplitude_weightedMeasure {n : ℕ} (hn : 4 ≤ n)
    (k : ℕ) (u : PhysicalSpace n) :
    Integrable (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A))
      (weightedMeasure n) := by
  unfold weightedMeasure
  apply (integrable_withDensity_iff_integrable_smul'
    (continuous_weightedDensity n).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
  apply ((integrableOn_weighted_sectorAmplitude (n - 4) n k u).smul
    (Gaussian.aN n / Real.pi ^ 4)).congr
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
  rw [ENNReal.toReal_ofReal (weightedDensity_nonneg hn hA), weightedDensity, mul_smul]
  rfl

end CVQKD.Resolution
