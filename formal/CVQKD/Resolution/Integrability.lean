import CVQKD.Resolution.Measure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

theorem coherentSector_finite_expansion (n k : ℕ) (A : ParameterMatrix) :
    coherentSector n k A = (k.factorial : ℂ)⁻¹ •
      ∑ p : Fin k → Fin 2 × Fin 2,
        (∏ i, A (p i).1 (p i).2) •
          polynomialVector (∏ i, pairPolynomial n (p i).1 (p i).2) := by
  rw [coherentSector_literal]
  rw [← Fintype.sum_prod_type (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2 • pairPolynomial n ij.1 ij.2), Fintype.sum_pow]
  simp only [Finset.prod_smul, map_sum, map_smul]

@[fun_prop] theorem continuous_coherentSector (n k : ℕ) :
    Continuous (coherentSector n k) := by
  change Continuous (fun A : ParameterMatrix => coherentSector n k A)
  simp_rw [coherentSector_finite_expansion]
  fun_prop

@[fun_prop] theorem continuous_normalizedSector (n k : ℕ) :
    Continuous (normalizedSector n k) := by
  unfold normalizedSector
  exact ((continuous_normalizingDeterminant.sqrt).pow n).smul (continuous_coherentSector n k)

@[fun_prop] theorem continuous_sectorMatrixElement (n k l : ℕ) (u v : PhysicalSpace n) :
    Continuous (sectorMatrixElement n k l u v) := by
  unfold sectorMatrixElement
  exact (continuous_const.inner (continuous_normalizedSector n k)).mul
    ((continuous_normalizedSector n l).inner continuous_const)

/-- The unnormalised finite-sector scalar polynomial. -/
def rawSectorMatrixElement (n k l : ℕ) (u v : PhysicalSpace n)
    (A : ParameterMatrix) : ℂ :=
  inner ℂ u (coherentSector n k A) * inner ℂ (coherentSector n l A) v

@[fun_prop] theorem continuous_rawSectorMatrixElement (n k l : ℕ) (u v : PhysicalSpace n) :
    Continuous (rawSectorMatrixElement n k l u v) := by
  unfold rawSectorMatrixElement
  exact (continuous_const.inner (continuous_coherentSector n k)).mul
    ((continuous_coherentSector n l).inner continuous_const)

theorem sectorMatrixElement_eq_det_smul (n k l : ℕ) (u v : PhysicalSpace n)
    {A : ParameterMatrix} (hA : A ∈ matrixBall) :
    sectorMatrixElement n k l u v A =
      normalizingDeterminant A ^ n • rawSectorMatrixElement n k l u v A := by
  simp only [sectorMatrixElement, normalizedSector, inner_smul_right_eq_smul,
    inner_smul_left_eq_smul, smul_mul_smul_comm]
  rw [← sq]
  change coherentPrefactor n A ^ 2 • rawSectorMatrixElement n k l u v A = _
  rw [coherentPrefactor_sq n A hA]

/-- The literal real Radon--Nikodym density before `ENNReal.ofReal`. -/
def manuscriptDensity (n : ℕ) (A : ParameterMatrix) : ℝ :=
  Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant A)⁻¹ ^ 4

theorem measurable_manuscriptDensity (n : ℕ) : Measurable (manuscriptDensity n) := by
  unfold manuscriptDensity
  exact measurable_const.mul ((continuous_normalizingDeterminant.measurable.inv).pow_const 4)

theorem manuscriptDensity_nonneg {n : ℕ} (hn : 4 ≤ n) (A : ParameterMatrix) :
    0 ≤ manuscriptDensity n A := by
  exact mul_nonneg (div_nonneg (Gaussian.aN_nonneg hn) (pow_nonneg Real.pi_pos.le _))
    (by positivity)

/-- Exact pointwise cancellation on the open matrix ball, including singular matrices. -/
theorem manuscriptDensity_smul_sectorMatrixElement {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) {A : ParameterMatrix} (hA : A ∈ matrixBall) :
    manuscriptDensity n A • sectorMatrixElement n k l u v A =
      (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) •
        rawSectorMatrixElement n k l u v A := by
  rw [sectorMatrixElement_eq_det_smul n k l u v hA, smul_smul]
  congr 1
  rw [pow_sub₀ _ (normalizingDeterminant_pos_of_mem hA).ne' hn, manuscriptDensity, inv_pow]
  ring

/-- The cancelled finite-sector integrand extends continuously to a compact box. -/
theorem integrableOn_weighted_rawSectorMatrixElement (n k l : ℕ)
    (u v : PhysicalSpace n) :
    IntegrableOn (fun A =>
      (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) •
        rawSectorMatrixElement n k l u v A) matrixBall volume := by
  have hcont : Continuous (fun A : ParameterMatrix =>
      (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) •
        rawSectorMatrixElement n k l u v A) := by
    exact (continuous_const.mul (continuous_normalizingDeterminant.pow (n - 4))).smul
      (continuous_rawSectorMatrixElement n k l u v)
  exact (hcont.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ParameterMatrix) 1)).mono_set matrixBall_subset_closedBall

/-- Every finite-sector scalar matrix element is integrable for the literal measure.
No sector-membership assumption on the two test vectors is required. -/
theorem integrable_sectorMatrixElement {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) :
    Integrable (sectorMatrixElement n k l u v) (manuscriptMeasure n) := by
  change Integrable (sectorMatrixElement n k l u v)
    ((volume.restrict matrixBall).withDensity (fun A => ENNReal.ofReal (manuscriptDensity n A)))
  apply (integrable_withDensity_iff_integrable_smul'
    (measurable_manuscriptDensity n).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
  apply (integrableOn_weighted_rawSectorMatrixElement n k l u v).congr
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
  rw [ENNReal.toReal_ofReal (manuscriptDensity_nonneg hn A)]
  exact (manuscriptDensity_smul_sectorMatrixElement hn k l u v hA).symm

/-- Exact conversion to ordinary real/imaginary Lebesgue integration with weight `D^(n-4)`. -/
theorem integral_sectorMatrixElement_eq_weighted {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) :
    (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) =
      ∫ A in matrixBall,
        (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) •
          rawSectorMatrixElement n k l u v A := by
  change (∫ A, sectorMatrixElement n k l u v A
    ∂(volume.restrict matrixBall).withDensity (fun A => ENNReal.ofReal (manuscriptDensity n A))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_manuscriptDensity n).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
  rw [ENNReal.toReal_ofReal (manuscriptDensity_nonneg hn A)]
  exact manuscriptDensity_smul_sectorMatrixElement hn k l u v hA

theorem normalizedCutoffMatrixElement_eq_sum (n K : ℕ) (u v : PhysicalSpace n)
    (A : ParameterMatrix) :
    inner ℂ u (normalizedCutoff n K A) * inner ℂ (normalizedCutoff n K A) v =
      ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
        sectorMatrixElement n k l u v A := by
  simp only [normalizedCutoff, inner_sum, sum_inner, Finset.sum_mul, Finset.mul_sum,
    sectorMatrixElement]
  exact Finset.sum_comm

/-- The literal projected/cutoff scalar integrand has a genuine Bochner integral. -/
theorem integrable_normalizedCutoffMatrixElement {n : ℕ} (hn : 4 ≤ n)
    (K : ℕ) (u v : PhysicalSpace n) :
    Integrable (fun A => inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v) (manuscriptMeasure n) := by
  simp_rw [normalizedCutoffMatrixElement_eq_sum]
  apply integrable_finsetSum
  intro k _
  apply integrable_finsetSum
  intro l _
  exact integrable_sectorMatrixElement hn k l u v

end CVQKD.Resolution
