import CVQKD.Parallel.Reconciliation.PrehashSeeded

/-! Retain an actual Option-valued decoded output in a finite classical kernel.
Existence on accepted support is proved by callers, not silently totalised. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {X I A : Type*} [MeasurableSpace X] [Fintype I] [Fintype A] [DecidableEq A]
  [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]

/-- Retain only actual successful decoder outputs. A `none` output contributes
no mass. The accepted-support theorem below proves when this loses no mass. -/
def refineSome (K : FiniteClassicalKernel X I) (guess : I → X → Option A)
    (hg : ∀ i, Measurable (guess i)) : FiniteClassicalKernel X (A × I) where
  weight ai x := if guess ai.2 x = some ai.1 then K.weight ai.2 x else 0
  measurable ai := Measurable.ite
    ((measurableSet_singleton (some ai.1)).preimage (hg ai.2))
    (K.measurable ai.2) measurable_const
  nonneg ai x := by split_ifs <;> simp [K.nonneg]
  total_le_one x := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply le_trans _ (K.total_le_one x)
    apply Finset.sum_le_sum
    intro i _
    cases h : guess i x with
    | none => simpa only [h, reduceCtorEq, ite_false, Finset.sum_const_zero] using K.nonneg i x
    | some a => simp [h]

/-- The marginal recovers the original kernel whenever `none` has zero weight. -/
theorem refineSome_marginal_weight (K : FiniteClassicalKernel X I)
    (guess : I → X → Option A) (hg : ∀ i, Measurable (guess i))
    (hsupport : ∀ i x, guess i x = none → K.weight i x = 0) (i : I) (x : X) :
    (∑ a, (K.refineSome guess hg).weight (a,i) x) = K.weight i x := by
  cases h : guess i x with
  | none => simp [refineSome, h, hsupport i x h]
  | some a => simp [refineSome, h]

/-- The unequal refined-output event is exactly the original wrong-guess event. -/
theorem refineSome_unequal_weight (K : FiniteClassicalKernel X I)
    (guess : I → X → Option A) (hg : ∀ i, Measurable (guess i))
    (hsupport : ∀ i x, guess i x = none → K.weight i x = 0)
    (target : I → A) (i : I) (x : X) :
    (∑ a, if a = target i then 0 else (K.refineSome guess hg).weight (a,i) x) =
      if guess i x = some (target i) then 0 else K.weight i x := by
  cases h : guess i x with
  | none => simp [refineSome, h, hsupport i x h]
  | some a =>
    rw [Finset.sum_eq_single a]
    · simp [refineSome, h]
    · intro b _ hba
      simp [refineSome, h, Ne.symm hba]
    · simp

section Integration
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E] {μ : Measure X}

/-- Exact operator-valued marginal after actual positive trace-class integration. -/
theorem refineSome_marginal (K : FiniteClassicalKernel X I)
    (guess : I → X → Option A) (hg : ∀ i, Measurable (guess i))
    (hsupport : ∀ i x, guess i x = none → K.weight i x = 0)
    {w : X → HermitianTC E} (hi : Integrable w μ)
    (hp : ∀ᵐ x ∂μ, Positive (w x)) (i : I) :
    (∑ a, (K.refineSome guess hg).mapDensity w μ (a,i)) = K.mapDensity w μ i := by
  let L := K.refineSome guess hg
  have hsum := densityIntegral_finset_sum Finset.univ
    (fun a => selectedDensity (L.weight (a,i)) w)
    (fun a _ => L.integrable_weighted hi (a,i))
    (fun a _ => selectedDensity_positive (Eventually.of_forall (L.nonneg (a,i))) hp)
  change (∑ a, densityIntegral (selectedDensity (L.weight (a,i)) w) μ) = _
  rw [← hsum]
  apply densityIntegral_congr_ae
  apply Eventually.of_forall
  intro x
  change (∑ a, L.weight (a,i) x • w x) = K.weight i x • w x
  rw [← Finset.sum_smul, refineSome_marginal_weight K guess hg hsupport]

omit [Fintype A] [DecidableEq A] [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)] in
/-- A weighted sum of output traces is the integral of its actual event weight.
The weights may select a mismatch event; all integrability is proved here. -/
theorem weighted_mapDensity_trace (K : FiniteClassicalKernel X I) (c : I → ℝ)
    {w : X → HermitianTC E} (hi : Integrable w μ)
    (hp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ i, c i * realTrace (K.mapDensity w μ i)) =
      ∫ x, (∑ i, c i * K.weight i x) * realTrace (w x) ∂μ := by
  have hti (i : I) : Integrable (fun x => K.weight i x * realTrace (w x)) μ := by
    have h := traceCLM.integrable_comp (K.integrable_weighted hi i)
    change Integrable (fun x => realTrace (selectedDensity (K.weight i) w x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  calc
    _ = ∑ i, ∫ x, c i * (K.weight i x * realTrace (w x)) ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mapDensity, densityIntegral_trace (K.integrable_weighted hi i)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hp)]
      simp only [selectedDensity, map_smul, smul_eq_mul]
      exact (integral_const_mul _ _).symm
    _ = ∫ x, ∑ i, c i * (K.weight i x * realTrace (w x)) ∂μ :=
      (integral_finsetSum _ (fun i _ => (hti i).const_mul (c i))).symm
    _ = _ := by simp only [Finset.sum_mul, mul_assoc]

omit [Fintype A] [DecidableEq A] [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)] in
/-- Two complementary actual kernels exhaust the input mass, with positive
integrability established before adding their output trace integrals. -/
theorem mapDensity_mass_partition {J : Type*} [Fintype J]
    (K : FiniteClassicalKernel X I) (L : FiniteClassicalKernel X J)
    (hKL : ∀ x, (∑ i, K.weight i x) + (∑ j, L.weight j x) = 1)
    {w : X → HermitianTC E} (hi : Integrable w μ)
    (hp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ i, realTrace (K.mapDensity w μ i)) + (∑ j, realTrace (L.mapDensity w μ j)) =
      ∫ x, realTrace (w x) ∂μ := by
  have hki (i : I) : Integrable (fun x => K.weight i x * realTrace (w x)) μ := by
    have h := traceCLM.integrable_comp (K.integrable_weighted hi i)
    change Integrable (fun x => realTrace (selectedDensity (K.weight i) w x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  have hli (j : J) : Integrable (fun x => L.weight j x * realTrace (w x)) μ := by
    have h := traceCLM.integrable_comp (L.integrable_weighted hi j)
    change Integrable (fun x => realTrace (selectedDensity (L.weight j) w x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  have hk : Integrable (fun x => (∑ i, K.weight i x) * realTrace (w x)) μ := by
    simpa only [Finset.sum_mul] using integrable_finsetSum Finset.univ (fun i _ => hki i)
  have hl : Integrable (fun x => (∑ j, L.weight j x) * realTrace (w x)) μ := by
    simpa only [Finset.sum_mul] using integrable_finsetSum Finset.univ (fun j _ => hli j)
  have hK := weighted_mapDensity_trace K (fun _ => 1) hi hp
  have hL := weighted_mapDensity_trace L (fun _ => 1) hi hp
  simp only [one_mul] at hK hL
  rw [hK, hL, ← integral_add hk hl]
  simp only [← add_mul, hKL, one_mul]

end Integration
end CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
