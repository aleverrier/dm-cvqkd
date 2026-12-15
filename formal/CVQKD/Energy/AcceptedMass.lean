import CVQKD.Energy.RetainedBall

/-! Accepted masses for an arbitrary measurable weight bounded by the observed
ball. No invariance assumption is needed. The high mass uses the actual
retained optical estimate; the input trace is preserved in the bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M : Type*} [Fintype M]

theorem AcceptanceBallBound.unit {R : ℝ} {a : Amplitudes M → ℝ}
    (hb : AcceptanceBallBound M R a) (α : Amplitudes M) : 0 ≤ a α ∧ a α ≤ 1 := by
  refine ⟨(hb α).1, (hb α).2.trans ?_⟩
  by_cases h : α ∈ amplitudeBall M R <;> simp [h]

variable [DecidableEq M] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

omit [SeparableSpace E] in
theorem integral_weightedDensity_trace_eq (a : Amplitudes M → ℝ)
    (T : HermitianTC (EveSpace (Occupation M) E)) :
    (∫ α, realTrace (weightedDensity M a T α)) =
      ∫ α, a α * realTrace (opticalDensity T α) ∂opticalMeasure M := by
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with α
  change realTrace ((a α * (Real.pi ^ Fintype.card M)⁻¹) • opticalDensity T α) = _
  rw [map_smul, smul_eq_mul]
  ring

theorem integral_weightedDensity_trace_le_ball {a : Amplitudes M → ℝ}
    (ha : Measurable a) {R : ℝ} (hb : AcceptanceBallBound M R a)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    (∫ α, realTrace (weightedDensity M a T α)) ≤
      ∫ α in amplitudeBall M R, realTrace (opticalDensity T α) ∂opticalMeasure M := by
  rw [integral_weightedDensity_trace_eq, ← integral_indicator (measurableSet_amplitudeBall R)]
  have hm : AEStronglyMeasurable (fun α => a α * realTrace (opticalDensity T α))
      (opticalMeasure M) := ha.aestronglyMeasurable.mul
        ((traceCLM (H := E)).continuous.comp (continuous_opticalDensity T)).aestronglyMeasurable
  have hi : Integrable (fun α => a α * realTrace (opticalDensity T α)) (opticalMeasure M) := by
    apply (integrable_opticalDensity_trace hT).mono' hm
    filter_upwards with α
    rw [Real.norm_of_nonneg (mul_nonneg (hb α).1 (opticalDensity_positive hT α).trace_nonneg)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb.unit α).2
      (opticalDensity_positive hT α).trace_nonneg
  apply integral_mono hi ((integrable_opticalDensity_trace hT).indicator (measurableSet_amplitudeBall R))
  intro α
  have hh := mul_le_mul_of_nonneg_right (hb α).2 (opticalDensity_positive hT α).trace_nonneg
  by_cases h : α ∈ amplitudeBall M R
  · simpa only [Set.indicator_of_mem h, one_mul] using hh
  · simpa only [Set.indicator_of_notMem h, zero_mul] using hh

variable [Nonempty M]

theorem integral_ball_highOpticalDensity_le (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    (∫ α in amplitudeBall M R,
      realTrace (opticalDensity (sandwichMap (1 - evePhotonCutoff K) T) α) ∂opticalMeasure M) ≤
      photonBallTail (Fintype.card M) (K + 1) R * realTrace T := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (photonBallTail_nonneg _ _ _) hT.trace_nonneg)).mp
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_opticalDensity_trace (sandwichMap_positive _ hT)).integrableOn
    (Eventually.of_forall (fun α => (opticalDensity_positive (sandwichMap_positive _ hT) α).trace_nonneg)),
    ENNReal.ofReal_mul (photonBallTail_nonneg _ _ _)]
  exact lintegral_ball_highOpticalDensity_le K hR hT

/-- The accepted high-energy mass is at most the exact ball tail times the
original trace, even when the input high-energy probability is large. -/
theorem integral_weighted_high_trace_le (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {a : Amplitudes M → ℝ} (ha : Measurable a) (hb : AcceptanceBallBound M R a)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    (∫ α, realTrace (weightedDensity M a (sandwichMap (1 - evePhotonCutoff K) T) α)) ≤
      photonBallTail (Fintype.card M) (K + 1) R * realTrace T :=
  (integral_weightedDensity_trace_le_ball ha hb (sandwichMap_positive _ hT)).trans
    (integral_ball_highOpticalDensity_le K hR hT)

end CVQKD.Energy
