import CVQKD.Parallel.ClippingAssembly.ActualDensity

/-! Actual-component sequential-filter assembly from explicit filter and
loss premises. The witness, its approximation, its mass and its marginal
bound are conclusions. This is not a ComponentCertificates instance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator
  CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry ContinuousLinearMap

section General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Normalize a positive trace-class reference by its actual real trace. -/
def reference (J : HermitianTC H) : HermitianTC H := (realTrace J)⁻¹ • J

theorem reference_positive {J : HermitianTC H} (hJ : Positive J) : Positive (reference J) :=
  hJ.smul (inv_nonneg.mpr hJ.trace_nonneg)

theorem reference_trace {J : HermitianTC H} (hJ : 1 ≤ realTrace J) :
    realTrace (reference J) = 1 := by
  simp only [reference, map_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one hJ))

theorem reference_rescale {J : HermitianTC H} (hJ : 1 ≤ realTrace J) :
    realTrace J • reference J = J := by
  rw [reference, smul_smul, mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one hJ)), one_smul]

theorem sandwich_trace_contraction (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1)
    {T : HermitianTC H} (hT : Positive T) : realTrace (sandwichMap A T) ≤ realTrace T := by
  have hsq : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
  exact (sandwichMap_trace_le A hT).trans (by
    simpa using mul_le_mul_of_nonneg_right hsq hT.trace_nonneg)

/-- Congruence by a bounded filter transports a scalar operator cap. -/
theorem sandwich_scalar_cap (F : H →L[ℂ] H) (hF : 0 ≤ F)
    {T J : HermitianTC H} {β : ℝ}
    (hJ : operator J = F ^ 2) (hT : operator T ≤ β • (1 : H →L[ℂ] H)) :
    operator (sandwichMap F T) ≤ β • operator J := by
  have hs : F.adjoint = F := ((nonneg_iff_isPositive _).mp hF).isSymmetric.clm_adjoint_eq
  have h := star_right_conjugate_le_conjugate hT F
  change F * operator T * F.adjoint ≤ F * (β • 1) * F.adjoint at h
  rw [hs, mul_smul_comm, mul_one, smul_mul_assoc, ← pow_two, ← hJ] at h
  change F * operator T * F.adjoint ≤ β • operator J
  rwa [hs]

/-- Trace normalization turns the cap beta J into (beta/alpha) sigma. -/
theorem scalar_reference_cap {J : HermitianTC H} (hJ : Positive J)
    {α β : ℝ} (hβ : 0 ≤ β) (hD1 : 1 ≤ realTrace J) (hDa : realTrace J ≤ 1 / α) :
    β • operator J ≤ (β / α) • operator (reference J) := by
  have he : operator J = realTrace J • operator (reference J) := by
    rw [← map_smul, reference_rescale hD1]
  rw [he, smul_smul]
  apply smul_le_smul_of_nonneg_right
  · simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hDa hβ
  · exact (nonneg_iff_isPositive _).mpr (reference_positive hJ)

end General

section Actual
variable (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
include hn hΛ

theorem firstWitness_mass (hG : AEStronglyMeasurable G volume)
    (hGn : ∀ y, ‖G y‖ ≤ 1) :
    (∫ z, realTrace (firstWitness n Λ G z) ∂recordMeasure n) ≤ 1 := by
  calc
    _ ≤ ∫ z, realTrace (componentDensity n Set.univ Λ z) ∂recordMeasure n :=
      integral_mono_ae (traceCLM.integrable_comp (firstWitness_integrable n Λ hG hGn))
        (traceCLM.integrable_comp (componentDensity_integrable_records n MeasurableSet.univ Λ))
        (Eventually.of_forall fun z => sandwich_trace_contraction (G z.2) (hGn z.2)
          (componentDensity_positive n Set.univ Λ z))
    _ = 1 := componentDensity_univ_integral_trace n hn Λ hΛ

theorem fullWitness_mass (hFn : ‖F‖ ≤ 1) (hG : AEStronglyMeasurable G volume)
    (hGn : ∀ y, ‖G y‖ ≤ 1) :
    (∫ z, realTrace (fullWitness n Λ F G z) ∂recordMeasure n) ≤ 1 := by
  apply le_trans _ (firstWitness_mass n hn Λ hΛ hG hGn)
  exact integral_mono_ae (traceCLM.integrable_comp (fullWitness_integrable n Λ F hG hGn))
    (traceCLM.integrable_comp (firstWitness_integrable n Λ hG hGn))
    (Eventually.of_forall fun z => sandwich_trace_contraction F hFn (firstWitness_positive n Λ G z))

/-- The exact integrated unhalved error. Only the two actual integrated
loss inequalities are quantitative hypotheses. -/
theorem fullWitness_error {εE εc : ℝ}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG : AEStronglyMeasurable G volume)
    (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hGc : ∀ y, operator (sandwichMap (G y) (bobConditional n Λ y)) ≤
      operator (bobConditional n Λ y))
    (hE : filterLoss F (eveMarginal n Λ) ≤ εE)
    (hc : (∫ y, gaussianDensity n (bobVariance Λ) y *
      filterLoss (G y) (bobConditional n Λ y)) ≤ εc) :
    Integrable (fun z => ‖componentDensity n Set.univ Λ z - fullWitness n Λ F G z‖)
      (recordMeasure n) ∧
    (∫ z, ‖componentDensity n Set.univ Λ z - fullWitness n Λ F G z‖ ∂recordMeasure n) ≤
      2 * Real.sqrt εc + 2 * Real.sqrt εE := by
  have hGn : ∀ y, ‖G y‖ ≤ 1 := fun y => positiveContraction_norm_le (G y) (hG0 y) (hG1 y)
  have hc' : (∫ z, filterLoss (G z.2) (componentDensity n Set.univ Λ z) ∂recordMeasure n) ≤ εc := by
    rw [firstLoss_integral n hn Λ hΛ hG hGn]
    exact hc
  have he' : (∫ z, filterLoss F (firstWitness n Λ G z) ∂recordMeasure n) ≤ εE := by
    rw [secondLoss_integral n hn Λ hΛ F hG hGn]
    exact (filterLoss_mono F hF0 hF1 (theta_positive n hn Λ hΛ hG hGn)
      (eveMarginal_positive n hn Λ hΛ) (theta_le_marginal n hn Λ hΛ hG hGn hGc)).trans hE
  have hω := componentDensity_integrable_records n MeasurableSet.univ Λ
  have hfirst := firstWitness_integrable n Λ hG hGn
  have hfull := fullWitness_integrable n Λ F hG hGn
  have hcGentle := integrated_gentle
    (hG.comp_quasiMeasurePreserving quasiMeasurePreserving_snd) hω
    (Eventually.of_forall fun z => hG0 z.2) (Eventually.of_forall fun z => hG1 z.2)
    (Eventually.of_forall (componentDensity_positive n Set.univ Λ))
    (Eventually.of_forall (actualDensity_rankOne n Λ))
    (componentDensity_univ_integral_trace n hn Λ hΛ).le hc'
  have heGentle := integrated_gentle (aestronglyMeasurable_const (b := F)) hfirst
    (Eventually.of_forall fun _ => hF0) (Eventually.of_forall fun _ => hF1)
    (Eventually.of_forall (firstWitness_positive n Λ G))
    (Eventually.of_forall (firstWitness_rankOne n Λ G))
    (firstWitness_mass n hn Λ hΛ hG hGn) he'
  refine ⟨(hω.sub hfull).norm, ?_⟩
  calc
    _ ≤ ∫ z, (‖componentDensity n Set.univ Λ z - firstWitness n Λ G z‖ +
        ‖firstWitness n Λ G z - fullWitness n Λ F G z‖) ∂recordMeasure n :=
      integral_mono_ae (hω.sub hfull).norm (hcGentle.1.add heGentle.1)
        (Eventually.of_forall fun z => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = (∫ z, ‖componentDensity n Set.univ Λ z - firstWitness n Λ G z‖ ∂recordMeasure n) +
        (∫ z, ‖firstWitness n Λ G z - fullWitness n Λ F G z‖ ∂recordMeasure n) :=
      integral_add hcGentle.1 heGentle.1
    _ ≤ _ := add_le_add hcGentle.2 heGentle.2

/-- Actual Alice marginal domination for every Bob record. The X register
is integrated only here; it remains present in the witness definition. -/
theorem fullWitness_domination {J : HermitianTC (CanonicalCopy n)} {α β : ℝ}
    (hF0 : 0 ≤ F) (hJ : Positive J) (hJop : operator J = F ^ 2)
    (hβ : 0 ≤ β) (hD1 : 1 ≤ realTrace J) (hDa : realTrace J ≤ 1 / α)
    (hGb : ∀ y, operator (sandwichMap (G y) (bobConditional n Λ y)) ≤
      β • (1 : CanonicalCopy n →L[ℂ] CanonicalCopy n)) (y : Outcome n) :
    operator (densityIntegral (fun x => fullWitness n Λ F G (x,y)) volume) ≤
      ((β / α) * gaussianDensity n (bobVariance Λ) y) • operator (reference J) := by
  rw [fullWitness_bobIntegral n hn Λ hΛ F G y, map_smul]
  have hp := gaussianDensity_nonneg n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  have hcap := (sandwich_scalar_cap F hF0 hJop (hGb y)).trans
    (scalar_reference_cap hJ hβ hD1 hDa)
  have h := smul_le_smul_of_nonneg_left hcap hp
  simpa only [smul_smul, mul_comm] using h

end Actual
end CVQKD.Parallel.ClippingAssembly
