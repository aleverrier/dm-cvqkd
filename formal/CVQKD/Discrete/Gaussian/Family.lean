import CVQKD.Discrete.Gaussian.Disturbance
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open MeasureTheory.Measure
namespace CVQKD.Discrete

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {S : X → H →L[ℂ] H} {A : X → G →L[ℂ] H}

theorem joint_ae (hs : AEStronglyMeasurable S μ) (ha : AEStronglyMeasurable A μ)
    (hp : ∀ᵐ x ∂μ, (S x).IsPositive) :
    AEStronglyMeasurable
      (fun x => if h : (S x).IsPositive then jointAmplitude h (A x) else 0) μ := by
  borelize (H →L[ℂ] H)
  have he : ∀ᵐ x ∂μ, S x ∈ Set.Ici (0 : H →L[ℂ] H) := by
    filter_upwards [hp] with x hx
    rw [Set.mem_Ici,nonneg_iff_isPositive]
    exact hx
  obtain ⟨g,hg,hp',heq⟩ := hs.exists_stronglyMeasurable_range_subset
    measurableSet_Ici Set.nonempty_Ici he
  have hpos : ∀ x, (g x).IsPositive := fun x => by
    rw [← nonneg_iff_isPositive]
    exact hp' x
  let W := fun (T : H →L[ℂ] H) (B : G →L[ℂ] H) =>
    if h : T.IsPositive then jointAmplitude h B else 0
  have hW : StronglyMeasurable (fun x => W (g x) (ha.mk A x)) := by
    simp only [W,dif_pos (hpos _)]
    exact joint_measurable hpos hg ha.stronglyMeasurable_mk
  apply hW.aestronglyMeasurable.congr
  filter_upwards [heq,ha.ae_eq_mk] with x hx hy
  exact congrArg₂ W hx.symm hy.symm

variable {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem bobAmplitude_joint :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobAmplitude n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  let _ := normalizedMeasure_probability n hn h0 h1
  let μ := (normalizedMeasure n η).prod (volume : Measure (Outcome n))
  have hb : ∀ᵐ p : ParameterMatrix × Outcome n ∂μ, (1 - p.1 * p.1.conjTranspose).PosDef :=
    quasiMeasurePreserving_fst.ae (ae_parameter_posDef n h1)
  have hc : AEStronglyMeasurable
      (fun p : ParameterMatrix × Outcome n => componentVector n p.1) μ :=
    (physicalEveEquiv n).continuous.comp_aestronglyMeasurable
      (coherent_measurable_ae (by omega : 0 < n) Prod.fst measurable_fst hb)
  have hconj : Continuous (conjugateFiniteCopyOutcome n) :=
    (CVQKD.Parallel.SourceReplacement.conjugationIsometry n).continuous
  have hm : AEStronglyMeasurable
      (fun p : ParameterMatrix × Outcome n => finiteCopyBobVector n p.1 p.2) μ := by
    have hu := (finiteCopyBobSplit n).continuous.comp_aestronglyMeasurable hc
    let B := EveSpace (Occupation (Fin n)) (EveSpace (Occupation (Fin n)) (CanonicalCopy n))
    have ht : Continuous (fun p : Outcome n × B =>
        eveBra (opticalCoherent (conjugateFiniteCopyOutcome n p.1)) p.2) :=
      (continuous_eveBra.comp (continuous_opticalCoherent.comp
        (hconj.comp continuous_fst))).clm_apply continuous_snd
    have h2 : AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => p.2) μ :=
      continuous_snd.aestronglyMeasurable
    have hz := ht.comp_aestronglyMeasurable (h2.prodMk hu)
    apply hz.congr
    exact Eventually.of_forall (fun _ => rfl)
  have ht := traceCLM.continuous.comp_aestronglyMeasurable
    (bobDensity_aestronglyMeasurable_joint n hn h0 h1)
  have hg : AEStronglyMeasurable
      (fun p : ParameterMatrix × Outcome n => gaussianDensity n (bobVariance p.1) p.2) μ :=
    ht.congr (hb.mono fun p hp => bobDensity_trace n (by omega) p.1 hp p.2)
  have hj := (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id :
      Continuous (fun x : ℝ => Real.pi ^ n * x)))).comp_aestronglyMeasurable hg
  have hv := continuous_amplitude.comp_aestronglyMeasurable
    (hj.aemeasurable.inv.aestronglyMeasurable.smul hm)
  apply hv.congr
  exact Eventually.of_forall (fun _ => rfl)

/-- Joint measurability on the parameter and Bob outcome space, for
a variable positive threshold. The zero fallback affects a null set. -/
theorem bobFilter_joint {R : ParameterMatrix → ℝ}
    (hr : AEStronglyMeasurable R (normalizedMeasure n η))
    (hr0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < R Λ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n =>
      if h : (R p.1 • operator (eveMarginal n p.1)).IsPositive then
        jointAmplitude h (bobAmplitude n p.1 p.2) else 0)
      ((normalizedMeasure n η).prod volume) := by
  have hs := hr.smul (operatorCLM.continuous.comp_aestronglyMeasurable
    (eveMarginal_aestronglyMeasurable n hn h0 h1))
  refine joint_ae (hs.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)
    (bobAmplitude_joint hn h0 h1) ?_
  have hp : ∀ᵐ Λ ∂normalizedMeasure n η, (R Λ • operator (eveMarginal n Λ)).IsPositive := by
    filter_upwards [hr0,ae_parameter_posDef n h1] with Λ hr' hΛ
    exact scaled_marginal_positive hΛ (by omega : 0 < n) hr'
  exact quasiMeasurePreserving_fst.ae hp

end CVQKD.Discrete
