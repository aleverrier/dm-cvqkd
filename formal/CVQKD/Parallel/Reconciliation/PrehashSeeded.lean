import CVQKD.Parallel.Reconciliation.PrehashKernel

/-! A concrete finite classical transition: first sample an independent seed,
then apply a fixed measurable deterministic output and acceptance rule. The
resulting family retains the seed in its public index. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
namespace CVQKD.Parallel.Reconciliation

variable {X J F : Type*} [MeasurableSpace X] [Fintype J] [Fintype F]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- The seed law is independent of the full record. Data-dependent output
and acceptance follow that draw. Missing mass is abort. -/
def seededSelectionKernel (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (out : F → X → J) (hout : ∀ f, Measurable (out f))
    (A : F → Set X) (hA : ∀ f, MeasurableSet (A f)) :
    FiniteClassicalKernel X (J × F) where
  weight q x := if x ∈ A q.2 ∧ out q.2 x = q.1 then p q.2 else 0
  measurable q := Measurable.ite
    ((hA q.2).inter ((measurableSet_singleton q.1).preimage (hout q.2)))
    measurable_const measurable_const
  nonneg q x := by split_ifs <;> simp [hp]
  total_le_one x := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ ≤ ∑ f, p f := by
        apply Finset.sum_le_sum
        intro f _
        by_cases hx : x ∈ A f
        · simp only [hx, true_and]
          simp
        · simp only [hx, false_and, if_false, Finset.sum_const_zero]
          exact hp f
      _ = 1 := hp1

/-- Independent private randomness is summed out after the prescribed output
is formed. In the actual protocol the private seed is `(raw target, F_ver)`,
and the output explicitly retains only the intended raw/public registers. -/
def randomizedSelectionKernel (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (out : F → X → J) (hout : ∀ f, Measurable (out f))
    (A : F → Set X) (hA : ∀ f, MeasurableSet (A f)) :
    FiniteClassicalKernel X J where
  weight j x := ∑ f, if x ∈ A f ∧ out f x = j then p f else 0
  measurable j := Finset.measurable_sum _ (fun f _ => Measurable.ite
    ((hA f).inter ((measurableSet_singleton j).preimage (hout f)))
    measurable_const measurable_const)
  nonneg j x := Finset.sum_nonneg (fun f _ => by split_ifs <;> simp [hp])
  total_le_one x := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ f, p f := by
        apply Finset.sum_le_sum
        intro f _
        by_cases hx : x ∈ A f
        · simp only [hx, true_and]
          simp
        · simp only [hx, false_and, if_false, Finset.sum_const_zero]
          exact hp f
      _ = 1 := hp1

/-- Exact total transition weight before tracing Eve or integrating records. -/
theorem randomizedSelectionKernel_total_weight
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (out : F → X → J) (hout : ∀ f, Measurable (out f))
    (A : F → Set X) (hA : ∀ f, MeasurableSet (A f)) (x : X) :
    (∑ j, (randomizedSelectionKernel p hp hp1 out hout A hA).weight j x) =
      ∑ f, if x ∈ A f then p f else 0 := by
  change (∑ j, ∑ f, if x ∈ A f ∧ out f x = j then p f else 0) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hx : x ∈ A f <;> simp [hx]

section Trace
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {μ : Measure X}

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
/-- Exact output trace for any finite classical kernel, using the actual
positive density integral and retaining its true continuous input measure. -/
theorem FiniteClassicalKernel.mapDensity_trace_eq (K : FiniteClassicalKernel X J)
    {w : X → HermitianTC E} (hwi : Integrable w μ)
    (hwp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ j, realTrace (K.mapDensity w μ j)) =
      ∫ x, (∑ j, K.weight j x) * realTrace (w x) ∂μ := by
  have hti (j : J) : Integrable (fun x => K.weight j x * realTrace (w x)) μ := by
    have h := traceCLM.integrable_comp (K.integrable_weighted hwi j)
    change Integrable (fun x => realTrace (selectedDensity (K.weight j) w x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  calc
    _ = ∑ j, ∫ x, K.weight j x * realTrace (w x) ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [FiniteClassicalKernel.mapDensity, densityIntegral_trace (K.integrable_weighted hwi j)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg j)) hwp)]
      simp only [selectedDensity, map_smul, smul_eq_mul]
    _ = ∫ x, ∑ j, K.weight j x * realTrace (w x) ∂μ :=
      (integral_finsetSum _ (fun j _ => hti j)).symm
    _ = _ := by simp_rw [Finset.sum_mul]

/-- Exact seed-averaged accepted mass, including arbitrary continuous honest
correlations and arbitrary separable Eve. -/
theorem randomizedSelectionKernel_trace
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (out : F → X → J) (hout : ∀ f, Measurable (out f))
    (A : F → Set X) (hA : ∀ f, MeasurableSet (A f))
    {w : X → HermitianTC E} (hwi : Integrable w μ)
    (hwp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ j, realTrace ((randomizedSelectionKernel p hp hp1 out hout A hA).mapDensity w μ j)) =
      ∑ f, p f * ∫ x, (A f).indicator (fun x => realTrace (w x)) x ∂μ := by
  have hti (f : F) : Integrable ((A f).indicator (fun x => realTrace (w x))) μ :=
    (traceCLM.integrable_comp hwi).indicator (hA f)
  rw [FiniteClassicalKernel.mapDensity_trace_eq _ hwi hwp]
  calc
    _ = ∫ x, ∑ f, p f * (A f).indicator (fun x => realTrace (w x)) x ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change (∑ j, (randomizedSelectionKernel p hp hp1 out hout A hA).weight j x) *
        realTrace (w x) = _
      rw [randomizedSelectionKernel_total_weight, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hx : x ∈ A f <;> simp [hx]
    _ = ∑ f, ∫ x, p f * (A f).indicator (fun x => realTrace (w x)) x ∂μ :=
      integral_finsetSum _ (fun f _ => (hti f).const_mul (p f))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      exact integral_const_mul _ _

end Trace
end CVQKD.Parallel.Reconciliation
