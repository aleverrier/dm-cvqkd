import CVQKD.Components.BobLaw
import CVQKD.TraceClass.PositiveFields

/-! Actual unrestricted Bob/Eve marginals, in the genuine trace norm.
Single-component facts hold at every valid parameter and every record.
Joint facts use the original normalized parameter measure for n at least 4. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Operator
  CVQKD.Resolution CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem bobDensity_aestronglyMeasurable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    AEStronglyMeasurable (bobDensity n Λ) volume := by
  apply aestronglyMeasurable_densityIntegral_right
    (f := fun z : Outcome n × Outcome n => componentDensity n Set.univ Λ (z.2,z.1))
  · exact (componentDensity_integrable_records n MeasurableSet.univ Λ).aestronglyMeasurable.prod_swap
  · exact Eventually.of_forall (componentDensity_bobFiber_integrable n hn Λ hΛ)
  · exact Eventually.of_forall fun y => Eventually.of_forall fun x =>
      componentDensity_positive n Set.univ Λ (x,y)

theorem bobDensity_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    Integrable (bobDensity n Λ) volume := by
  apply integrable_of_positive_trace (bobDensity_aestronglyMeasurable n hn Λ hΛ)
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ))
  exact (integrable_gaussianDensity n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))).congr
      (Eventually.of_forall fun y => (bobDensity_trace n hn Λ hΛ y).symm)

theorem bobConditional_aestronglyMeasurable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    AEStronglyMeasurable (bobConditional n Λ) volume := by
  have hp : Measurable (gaussianDensity n (bobVariance Λ)) :=
    (measurable_gaussianDensity n).comp (measurable_const.prodMk measurable_id)
  exact hp.inv.aestronglyMeasurable.smul (bobDensity_aestronglyMeasurable n hn Λ hΛ)

theorem bobConditional_norm (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    ‖bobConditional n Λ y‖ = 1 :=
  (bobConditional_positive n hn Λ hΛ y).traceNorm_eq.trans
    (bobConditional_trace n hn Λ hΛ y)

theorem bobConditional_weighted_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    Integrable (fun y => gaussianDensity n (bobVariance Λ) y • bobConditional n Λ y)
      volume :=
  (bobDensity_integrable n hn Λ hΛ).congr
    (Eventually.of_forall (bobDensity_eq_density_smul_conditional n hn Λ hΛ))

theorem eveMarginal_positive (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    Positive (eveMarginal n Λ) :=
  densityIntegral_positive (bobDensity_integrable n hn Λ hΛ)
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ))

theorem eveMarginal_trace (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    realTrace (eveMarginal n Λ) = 1 := by
  rw [eveMarginal, densityIntegral_trace (bobDensity_integrable n hn Λ hΛ)
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ))]
  simp_rw [bobDensity_trace n hn Λ hΛ]
  exact integral_gaussianDensity n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))

theorem eveMarginal_norm (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    ‖eveMarginal n Λ‖ = 1 :=
  (eveMarginal_positive n hn Λ hΛ).traceNorm_eq.trans (eveMarginal_trace n hn Λ hΛ)

theorem bobDensity_average (n : ℕ) (Λ : ParameterMatrix) :
    densityIntegral (bobDensity n Λ) volume = eveMarginal n Λ := rfl

theorem bobConditional_weighted_average (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    densityIntegral (fun y => gaussianDensity n (bobVariance Λ) y • bobConditional n Λ y)
      volume = eveMarginal n Λ := by
  exact densityIntegral_congr_ae (Eventually.of_forall fun y =>
    (bobDensity_eq_density_smul_conditional n hn Λ hΛ y).symm)

theorem ae_parameter_posDef (n : ℕ) {η : ℝ} (hη1 : η < 1) :
    ∀ᵐ Λ ∂normalizedMeasure n η, (1 - Λ * Λ.conjTranspose).PosDef :=
  Measure.ae_smul_measure (ae_mem_matrixBall_truncatedMeasure n hη1) _

theorem bobDensity_aestronglyMeasurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobDensity n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  let ν := normalizedMeasure n η
  let := normalizedMeasure_probability n hn hη0 hη1
  have he := ((MeasurePreserving.id ν).prod
    (measurePreserving_swap (μ := (volume : Measure (Outcome n)))
      (ν := (volume : Measure (Outcome n))))).comp
      (measurePreserving_prodAssoc ν (volume : Measure (Outcome n)) volume)
  have hm := (componentDensity_aestronglyMeasurable_joint n hn hη0 hη1
    MeasurableSet.univ).comp_quasiMeasurePreserving he.quasiMeasurePreserving
  have hΛ : ∀ᵐ p : ParameterMatrix × Outcome n ∂ν.prod volume,
      (1 - p.1 * p.1.conjTranspose).PosDef :=
    quasiMeasurePreserving_fst.ae (ae_parameter_posDef n hη1)
  apply aestronglyMeasurable_densityIntegral_right
    (f := fun p : (ParameterMatrix × Outcome n) × Outcome n =>
      componentDensity n Set.univ p.1.1 (p.2,p.1.2))
  · exact hm
  · exact hΛ.mono fun p hp => componentDensity_bobFiber_integrable n (by omega) p.1 hp p.2
  · exact Eventually.of_forall fun p => Eventually.of_forall fun x =>
      componentDensity_positive n Set.univ p.1 (x,p.2)

theorem bobDensity_integrable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (fun p : ParameterMatrix × Outcome n => bobDensity n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  apply (integrable_prod_iff (bobDensity_aestronglyMeasurable_joint n hn hη0 hη1)).mpr
  constructor
  · exact (ae_parameter_posDef n hη1).mono fun Λ hΛ => bobDensity_integrable n (by omega) Λ hΛ
  · apply (integrable_const (1 : ℝ)).congr
    filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
    change (1 : ℝ) = ∫ y, traceNorm (bobDensity n Λ y)
    simp_rw [(bobDensity_positive n (by omega) Λ hΛ _).traceNorm_eq,
      bobDensity_trace n (by omega) Λ hΛ]
    exact (integral_gaussianDensity n
      (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))).symm

theorem bobConditional_aestronglyMeasurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobConditional n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  have hm := bobDensity_aestronglyMeasurable_joint n hn hη0 hη1
  have ht := traceCLM.continuous.comp_aestronglyMeasurable hm
  apply (ht.aemeasurable.inv.aestronglyMeasurable.smul hm).congr
  have hΛ : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      (1 - p.1 * p.1.conjTranspose).PosDef :=
    quasiMeasurePreserving_fst.ae (ae_parameter_posDef n hη1)
  filter_upwards [hΛ] with p hp
  exact congrArg (fun t : ℝ => t⁻¹ • bobDensity n p.1 p.2)
    (bobDensity_trace n (by omega) p.1 hp p.2)

theorem bobConditional_weighted_integrable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (fun p : ParameterMatrix × Outcome n =>
      gaussianDensity n (bobVariance p.1) p.2 • bobConditional n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  apply (bobDensity_integrable_joint n hn hη0 hη1).congr
  have hΛ : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      (1 - p.1 * p.1.conjTranspose).PosDef :=
    quasiMeasurePreserving_fst.ae (ae_parameter_posDef n hη1)
  exact hΛ.mono fun p hp => bobDensity_eq_density_smul_conditional n (by omega) p.1 hp p.2

theorem eveMarginal_aestronglyMeasurable (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (eveMarginal n) (normalizedMeasure n η) := by
  apply aestronglyMeasurable_densityIntegral_right
    (bobDensity_aestronglyMeasurable_joint n hn hη0 hη1)
  · exact (ae_parameter_posDef n hη1).mono fun Λ hΛ => bobDensity_integrable n (by omega) Λ hΛ
  · exact (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
      Eventually.of_forall (bobDensity_positive n (by omega) Λ hΛ)

theorem eveMarginal_integrable (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (eveMarginal n) (normalizedMeasure n η) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  apply (integrable_const (1 : ℝ)).mono' (eveMarginal_aestronglyMeasurable n hn hη0 hη1)
  exact (ae_parameter_posDef n hη1).mono fun Λ hΛ => (eveMarginal_norm n (by omega) Λ hΛ).le

end CVQKD.Components
