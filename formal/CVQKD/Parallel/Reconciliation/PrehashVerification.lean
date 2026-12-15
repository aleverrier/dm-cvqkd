import CVQKD.Parallel.Reconciliation.PrehashKernel

/-! Independent verification is sampled after a fixed decoder guess. The
proof averages the finite two-universal collision bound against the arbitrary
full density, retaining Eve and every continuous honest correlation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap

variable {X Z F T E : Type*} [MeasurableSpace X] [Fintype Z] [Fintype F]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace (Option Z)] [MeasurableSingletonClass (Option Z)]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
  {μ : Measure X}

/-- The decoder's output has no seed argument. `none` is decoding failure. -/
def wrongVerificationSet (raw : X → Z) (guess : X → Option Z)
    (hash : F → Z → T) (f : F) : Set X :=
  {x | ∃ z, guess x = some z ∧ raw x ≠ z ∧ hash f (raw x) = hash f z}

/-- Later acceptance can only reduce this incorrect-collision event. -/
def verificationBadWeight (p : F → ℝ) (raw : X → Z) (guess : X → Option Z)
    (hash : F → Z → T) (a : F → X → ℝ) (f : F) (x : X) : ℝ :=
  p f * (wrongVerificationSet raw guess hash f).indicator (a f) x

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem wrongVerificationSet_measurable (raw : X → Z) (guess : X → Option Z)
    (hash : F → Z → T) (hr : Measurable raw) (hg : Measurable guess)
    (hh : ∀ f, Measurable (hash f)) (f : F) :
    MeasurableSet (wrongVerificationSet raw guess hash f) := by
  unfold wrongVerificationSet
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro z
  exact (measurableSet_eq_fun hg measurable_const).inter
    ((measurableSet_eq_fun hr measurable_const).compl.inter
      ((measurableSet_singleton (hash f z)).preimage ((hh f).comp hr)))

theorem verificationBadWeight_measurable (p : F → ℝ) (raw : X → Z)
    (guess : X → Option Z) (hash : F → Z → T) (a : F → X → ℝ)
    (hr : Measurable raw) (hg : Measurable guess) (hh : ∀ f, Measurable (hash f))
    (ha : ∀ f, Measurable (a f)) (f : F) :
    Measurable (verificationBadWeight p raw guess hash a f) :=
  measurable_const.mul ((ha f).indicator
    (wrongVerificationSet_measurable raw guess hash hr hg hh f))

set_option linter.unusedSectionVars false in
theorem verificationBadWeight_nonneg (p : F → ℝ) (raw : X → Z)
    (guess : X → Option Z) (hash : F → Z → T) (a : F → X → ℝ)
    (hp : ∀ f, 0 ≤ p f) (ha : ∀ f x, 0 ≤ a f x) (f : F) (x : X) :
    0 ≤ verificationBadWeight p raw guess hash a f x := by
  classical
  unfold verificationBadWeight
  apply mul_nonneg (hp f)
  by_cases hx : x ∈ wrongVerificationSet raw guess hash f <;> simp [hx, ha]

set_option linter.unusedSectionVars false in
theorem verificationBadWeight_le_seed (p : F → ℝ) (raw : X → Z)
    (guess : X → Option Z) (hash : F → Z → T) (a : F → X → ℝ)
    (hp : ∀ f, 0 ≤ p f) (ha : ∀ f x, a f x ≤ 1) (f : F) (x : X) :
    verificationBadWeight p raw guess hash a f x ≤ p f := by
  classical
  unfold verificationBadWeight
  by_cases hx : x ∈ wrongVerificationSet raw guess hash f
  · simp only [Set.indicator_of_mem hx]
    exact (mul_le_mul_of_nonneg_left (ha f x) (hp f)).trans_eq (mul_one _)
  · simp [hx, hp]

/-- Two-universality is the explicitly displayed finite collision premise.
The arbitrary guess is fixed before the seed is sampled. -/
theorem sum_verificationBadWeight_le
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (raw : X → Z) (guess : X → Option Z) (hash : F → Z → T)
    (a : F → X → ℝ) (ha : ∀ f x, a f x ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h2 : ∀ z z' : Z, z ≠ z' →
      (∑ f, if hash f z = hash f z' then p f else 0) ≤ ε) (x : X) :
    (∑ f, verificationBadWeight p raw guess hash a f x) ≤ ε := by
  classical
  cases hg : guess x with
  | none =>
      simpa [verificationBadWeight, wrongVerificationSet, hg] using hε
  | some z =>
      by_cases hz : raw x = z
      · simpa [verificationBadWeight, wrongVerificationSet, hg, hz] using hε
      · calc
          _ ≤ ∑ f, if hash f (raw x) = hash f z then p f else 0 := by
            apply Finset.sum_le_sum
            intro f _
            by_cases hc : hash f (raw x) = hash f z
            · simpa only [if_pos hc] using
                verificationBadWeight_le_seed p raw guess hash a hp ha f x
            · simp [verificationBadWeight, wrongVerificationSet, hg, hz, hc]
          _ ≤ ε := h2 (raw x) z hz

/-- Incorrect-reconciliation accepted mass is bounded with arbitrary
separable Eve, using the actual trace of the selected density integrals. -/
theorem incorrectAccepted_mass_le
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (raw : X → Z) (guess : X → Option Z) (hash : F → Z → T)
    (a : F → X → ℝ) (ha0 : ∀ f x, 0 ≤ a f x) (ha1 : ∀ f x, a f x ≤ 1)
    (hr : Measurable raw) (hg : Measurable guess) (hh : ∀ f, Measurable (hash f))
    (ha : ∀ f, Measurable (a f))
    (ε : ℝ) (hε : 0 ≤ ε)
    (h2 : ∀ z z' : Z, z ≠ z' →
      (∑ f, if hash f z = hash f z' then p f else 0) ≤ ε)
    {w : X → HermitianTC E} (hwi : Integrable w μ)
    (hwp : ∀ᵐ x ∂μ, Positive (w x)) (hwm : (∫ x, realTrace (w x) ∂μ) ≤ 1) :
    (∑ f, realTrace (densityIntegral
      (selectedDensity (verificationBadWeight p raw guess hash a f) w) μ)) ≤ ε := by
  classical
  let b := verificationBadWeight p raw guess hash a
  have hb0 (f : F) (x : X) : 0 ≤ b f x :=
    verificationBadWeight_nonneg p raw guess hash a hp ha0 f x
  have hb1 (f : F) (x : X) : b f x ≤ 1 := by
    apply (verificationBadWeight_le_seed p raw guess hash a hp ha1 f x).trans
    exact (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ f)).trans_eq hp1
  have hbm (f : F) : AEStronglyMeasurable (b f) μ :=
    (verificationBadWeight_measurable p raw guess hash a hr hg hh ha f).aestronglyMeasurable
  have hbi (f : F) := selectedDensity_integrable (hbm f)
    (Eventually.of_forall (hb0 f)) (Eventually.of_forall (hb1 f)) hwi
  have hbp (f : F) := selectedDensity_positive (Eventually.of_forall (hb0 f)) hwp
  have hti (f : F) : Integrable (fun x => b f x * realTrace (w x)) μ := by
    have h := traceCLM.integrable_comp (hbi f)
    change Integrable (fun x => realTrace (selectedDensity (b f) w x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  calc
    _ = ∑ f, ∫ x, b f x * realTrace (w x) ∂μ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [densityIntegral_trace (hbi f) (hbp f)]
      simp only [selectedDensity, map_smul, smul_eq_mul]
    _ = ∫ x, ∑ f, b f x * realTrace (w x) ∂μ :=
      (integral_finsetSum _ (fun f _ => hti f)).symm
    _ ≤ ∫ x, ε * realTrace (w x) ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun f _ => hti f))
        ((traceCLM.integrable_comp hwi).const_mul ε)
      filter_upwards [hwp] with x hx
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_verificationBadWeight_le p hp raw guess hash a ha1 ε hε h2 x) hx.trace_nonneg
    _ = ε * ∫ x, realTrace (w x) ∂μ := integral_const_mul _ _
    _ ≤ ε := (mul_le_mul_of_nonneg_left hwm hε).trans_eq (mul_one _)

end CVQKD.Parallel.Reconciliation
