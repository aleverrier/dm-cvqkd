import CVQKD.Parallel.Reconciliation.PrehashIntegral

/-! Finite classical outputs are finite-indexed families of the existing
`HermitianTC E`. A kernel acts on the full retained continuous record, and the
same explicit positive integral is used for a real state and its witness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap

variable {X I E : Type*} [MeasurableSpace X] [Fintype I]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- A finite, possibly aborting classical transition on the full record.
Missing mass is abort; no accepted state is renormalised. -/
structure FiniteClassicalKernel (X I : Type*) [MeasurableSpace X] [Fintype I] where
  weight : I → X → ℝ
  measurable : ∀ i, Measurable (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  total_le_one : ∀ x, ∑ i, weight i x ≤ 1

namespace FiniteClassicalKernel

theorem weight_le_one (K : FiniteClassicalKernel X I) (i : I) (x : X) :
    K.weight i x ≤ 1 := by
  exact (Finset.single_le_sum (fun j _ => K.nonneg j x) (Finset.mem_univ i)).trans
    (K.total_le_one x)

/-- Actual finite output family, formed by positive trace-class integration. -/
def mapDensity (K : FiniteClassicalKernel X I) (f : X → HermitianTC E)
    (μ : Measure X) : I → HermitianTC E :=
  fun i => densityIntegral (selectedDensity (K.weight i) f) μ

theorem integrable_weighted (K : FiniteClassicalKernel X I)
    {f : X → HermitianTC E} (hf : Integrable f μ) (i : I) :
    Integrable (selectedDensity (K.weight i) f) μ :=
  selectedDensity_integrable (K.measurable i).aestronglyMeasurable
    (Eventually.of_forall (K.nonneg i)) (Eventually.of_forall (K.weight_le_one i)) hf

theorem mapDensity_positive (K : FiniteClassicalKernel X I)
    {f : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (i : I) : Positive (K.mapDensity f μ i) :=
  densityIntegral_positive (K.integrable_weighted hf i)
    (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hp)

theorem mapDensity_add (K : FiniteClassicalKernel X I)
    {f g : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) (hgp : ∀ᵐ x ∂μ, Positive (g x)) (i : I) :
    K.mapDensity (fun x => f x + g x) μ i = K.mapDensity f μ i + K.mapDensity g μ i := by
  change densityIntegral (fun x => K.weight i x • (f x + g x)) μ = _
  simp_rw [smul_add]
  exact densityIntegral_add (K.integrable_weighted hf i) (K.integrable_weighted hg i)
    (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hfp)
    (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hgp)

theorem mapDensity_smul (K : FiniteClassicalKernel X I)
    {f : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) {a : ℝ} (ha : 0 ≤ a) (i : I) :
    K.mapDensity (fun x => a • f x) μ i = a • K.mapDensity f μ i := by
  have he : (fun x => K.weight i x • a • f x) = (fun x => a • K.weight i x • f x) := by
    funext x
    rw [smul_comm]
  change densityIntegral (fun x => K.weight i x • a • f x) μ = _
  rw [he]
  exact densityIntegral_smul (K.integrable_weighted hf i)
    (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hp) ha

/-- The map is trace-nonincreasing on positive inputs, with arbitrary Eve. -/
theorem mapDensity_trace_le (K : FiniteClassicalKernel X I)
    {f : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    (∑ i, realTrace (K.mapDensity f μ i)) ≤ ∫ x, realTrace (f x) ∂μ := by
  have hti (i : I) : Integrable (fun x => K.weight i x * realTrace (f x)) μ := by
    have h := traceCLM.integrable_comp (K.integrable_weighted hf i)
    change Integrable (fun x => realTrace (selectedDensity (K.weight i) f x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  calc
    _ = ∑ i, ∫ x, K.weight i x * realTrace (f x) ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mapDensity, densityIntegral_trace (K.integrable_weighted hf i)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hp)]
      simp only [selectedDensity, map_smul, smul_eq_mul]
    _ = ∫ x, ∑ i, K.weight i x * realTrace (f x) ∂μ :=
      (integral_finsetSum _ (fun i _ => hti i)).symm
    _ ≤ ∫ x, realTrace (f x) ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hti i))
        (traceCLM.integrable_comp hf)
      filter_upwards [hp] with x hx
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (K.total_le_one x) hx.trace_nonneg).trans_eq
        (one_mul _)

/-- A single common full-record transition contracts the genuine integrated
trace-norm error into the sum of the output block trace norms. -/
theorem mapDensity_distance_le (K : FiniteClassicalKernel X I)
    {f g : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) (hgp : ∀ᵐ x ∂μ, Positive (g x)) :
    (∑ i, ‖K.mapDensity f μ i - K.mapDensity g μ i‖) ≤
      ∫ x, ‖f x - g x‖ ∂μ := by
  have hei (i : I) : Integrable (fun x => K.weight i x * ‖f x - g x‖) μ := by
    have hi := (K.integrable_weighted hf i).sub (K.integrable_weighted hg i)
    convert hi.norm using 1
    funext x
    change K.weight i x * ‖f x - g x‖ = ‖K.weight i x • f x - K.weight i x • g x‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (K.nonneg i x)]
  calc
    _ ≤ ∑ i, ∫ x, K.weight i x * ‖f x - g x‖ ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      have h := densityIntegral_sub_norm_le (K.integrable_weighted hf i)
        (K.integrable_weighted hg i)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hfp)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hgp)
      simpa only [mapDensity, selectedDensity, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (K.nonneg i _)] using h
    _ = ∫ x, ∑ i, K.weight i x * ‖f x - g x‖ ∂μ :=
      (integral_finsetSum _ (fun i _ => hei i)).symm
    _ ≤ ∫ x, ‖f x - g x‖ ∂μ := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => hei i)) (hf.sub hg).norm
      intro x
      change (∑ i, K.weight i x * ‖f x - g x‖) ≤ ‖f x - g x‖
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (K.total_le_one x) (norm_nonneg _)).trans_eq
        (one_mul _)

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
/-- A deterministic implication into the virtual event makes early virtual
selection exactly invisible to the good accepted output. -/
theorem mapDensity_indicator_eq (K : FiniteClassicalKernel X I)
    (A : Set X) (hK : ∀ i x, x ∉ A → K.weight i x = 0)
    (f : X → HermitianTC E) : K.mapDensity (A.indicator f) μ = K.mapDensity f μ := by
  classical
  funext i
  unfold mapDensity
  congr 1
  funext x
  by_cases hx : x ∈ A
  · simp [selectedDensity, hx]
  · simp [selectedDensity, hx, hK i x hx]

end FiniteClassicalKernel
end CVQKD.Parallel.Reconciliation
