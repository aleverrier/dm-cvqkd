import CVQKD.Operator.RadialPushforward
import CVQKD.Operator.SectorDefect
import CVQKD.Operator.Normalization

/-! Unconditional finite-energy domination for the actual pair cutoff and the
FULL normalized coherent family. Every radial, projected-resolution, trace and
truncated-block premise is discharged by the imported proved results. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

/-- Actual full-mixture construction, positivity and exact finite positive trace. -/
theorem truncatedFullMixture (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (coherentRankOne n) (truncatedMeasure n η) ∧
    0 ≤ truncatedOperator n η ∧
    0 < normalizingMass n η ∧
    (truncatedMeasure n η) Set.univ = ENNReal.ofReal (normalizingMass n η) ∧
    positiveOperatorTrace (truncatedOperator n η) =
      ENNReal.ofReal (normalizingMass n η) := by
  refine ⟨integrable_coherentRankOne n (by omega) hη1,
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
      (truncatedOperator_isPositive n (by omega) hη1),
    normalizingMass_pos n hn hη0 hη1, truncatedMeasure_univ hn hη0.le hη1, ?_⟩
  rw [truncatedOperator_trace_eq_measure n (by omega) hη1,
    truncatedMeasure_univ hn hη0.le hη1]

/-- The exact omitted radial identity for the actual projected coherent norm. -/
theorem omittedProjectedNormRadialIdentity (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    IntegrableOn (fun A => ‖normalizedSector n k A‖ ^ 2)
      (truncatedDomain η)ᶜ (manuscriptMeasure n) ∧
    (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2
      ∂manuscriptMeasure n) = Gaussian.radialOmittedIntegral n k η :=
  ⟨integrableOn_omitted_normalizedSector_norm_sq hn k η,
    integral_omitted_normalizedSector_norm_sq hn k η⟩

/-- Positive actual sector defect and its ordinary complex linear-algebra trace. -/
theorem finiteSectorDefectTrace (n : ℕ) (hn : 4 ≤ n) (k : ℕ) {η : ℝ}
    (hη1 : η < 1) :
    0 ≤ sectorDefect n k η ∧
    LinearMap.trace ℂ (pairSector n k) (sectorDefect n k η).toLinearMap =
      (Gaussian.radialOmittedIntegral n k η : ℂ) := by
  refine ⟨(ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (sectorDefect_isPositive n hn k hη1), ?_⟩
  rw [sectorDefect_trace_eq_omitted_integral_complex n hn k hη1,
    integral_omitted_normalizedSector_norm_sq hn k η]

/-- Direct instantiation of the completed scalar radial-tail theorem. -/
theorem omittedProjectedNorm_le_errorBound (n : ℕ) (hn : 4 ≤ n) (k K : ℕ)
    (hk : k ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2
      ∂manuscriptMeasure n) ≤ errorBound n K η := by
  rw [integral_omitted_normalizedSector_norm_sq hn k η]
  exact Gaussian.scalar_radial_tail hn hk hη0 hη1

theorem sectorDefect_le_errorBound (n : ℕ) (hn : 4 ≤ n) (k K : ℕ)
    (hk : k ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    sectorDefect n k η ≤ errorBound n K η • (1 : pairSector n k →L[ℂ] pairSector n k) :=
  sectorDefect_le_smul_one_of_omitted_norm_le n hn k hη1
    (omittedProjectedNorm_le_errorBound n hn k K hk hη0 hη1)

/-- Ambient Loewner order and unrestricted all-vector integral inequality.
No positivity assumption on 1-errorBound and no extra sector-count factor. -/
theorem finiteEnergyOperatorDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    (1 - errorBound n K η) • pairCutoffProjection n K ≤ truncatedOperator n η ∧
    ∀ h : PhysicalSpace n,
      Integrable (fun A => ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2)
        (truncatedMeasure n η) ∧
      (1 - errorBound n K η) * ‖pairCutoffProjection n K h‖ ^ 2 ≤
        ∫ A, ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2 ∂truncatedMeasure n η := by
  have hdom := truncatedOperator_lower_bound_of_sector n hn K hη1 (1 - errorBound n K η)
    (fun k hk u hu => sector_lower_bound_of_omitted_norm_le n hn k hη1
      (omittedProjectedNorm_le_errorBound n hn k K hk hη0 hη1) u hu)
  refine ⟨hdom.1, fun h => ⟨?_, hdom.2 h⟩⟩
  have hi := integrable_diagonal_rankOne (ψ := normalizedCoherent n)
    (by convert! integrable_coherentRankOne n (by omega) hη1 using 1) h
  simpa only [norm_inner_symm h] using hi

/-- Probability normalization preserves the original full coherent family;
the consistency bound uses the actual pair-cutoff rank, with no rank formula assumed. -/
theorem normalizedGaussianDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    IsProbabilityMeasure (normalizedMeasure n η) ∧
    Integrable (coherentRankOne n) (normalizedMeasure n η) ∧
    normalizedOperator n η = ∫ A, coherentRankOne n A ∂normalizedMeasure n η ∧
    0 ≤ normalizedOperator n η ∧
    positiveOperatorTrace (normalizedOperator n η) = 1 ∧
    pairCutoffProjection n K ≤
      (normalizingMass n η / (1 - errorBound n K η)) • normalizedOperator n η ∧
    (Module.finrank ℂ (pairCutoff n K) : ℝ) ≤
      normalizingMass n η / (1 - errorBound n K η) :=
  normalizedGaussianDomination_of_mass_and_domination n hn K hη0 hη1 herr
    (truncatedMeasure_univ hn hη0.le hη1)
    (finiteEnergyOperatorDomination n hn K hη0 hη1).1

end CVQKD.Operator
