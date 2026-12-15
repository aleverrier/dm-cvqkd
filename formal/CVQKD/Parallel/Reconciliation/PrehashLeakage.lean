import CVQKD.Parallel.Reconciliation.PrehashKernel

/-! Finite transcript leakage from an actual continuous honest extension.
The entire old public record `C`, independent seed `F`, and data-dependent
message `M` are retained. The seed law is included in the normalized reference;
only the message alphabet is charged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap

variable {X Z C F M E : Type*} [MeasurableSpace X]
  [Fintype C] [Fintype F] [Fintype M] [Nonempty M]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- A finite transcript selection is applied while the honest record `X`
is still present. It may depend on the raw word, every old announcement,
the fixed seed and the new message. -/
def leakedOutput (p : F → ℝ) (a : Z → C → F → M → X → ℝ)
    (w : Z → C → X → HermitianTC E) (μ : Measure X) :
    Z → C → F → M → HermitianTC E :=
  fun z c f m => p f • densityIntegral (selectedDensity (a z c f m) (w z c)) μ

/-- Full normalized public reference. In the protocol `M` is the product
of the syndrome and verification tag alphabets, of size `2^(m+r_ver)`. -/
def leakedReference (p : F → ℝ) (σ : C → HermitianTC E) : C → F → M → HermitianTC E :=
  fun c f _ => (p f / Fintype.card M) • σ c

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem leakedReference_positive (p : F → ℝ) (σ : C → HermitianTC E)
    (hp : ∀ f, 0 ≤ p f) (hσ : ∀ c, Positive (σ c)) (c : C) (f : F) (m : M) :
    Positive (leakedReference p σ c f m) :=
  (hσ c).smul (div_nonneg (hp f) (Nat.cast_nonneg _))

set_option linter.unusedSectionVars false in
/-- Independent seed lengths do not appear in the leakage factor. -/
theorem leakedReference_trace (p : F → ℝ) (σ : C → HermitianTC E)
    (hp1 : ∑ f, p f = 1) (hσ1 : ∑ c, realTrace (σ c) = 1) :
    (∑ c, ∑ f, ∑ m : M, realTrace (leakedReference p σ c f m)) = 1 := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [leakedReference, map_smul, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have he (c : C) (f : F) :
      (Fintype.card M : ℝ) * (p f / Fintype.card M * realTrace (σ c)) =
        p f * realTrace (σ c) := by field_simp
  simp_rw [he, ← Finset.sum_mul, hp1, one_mul]
  exact hσ1

set_option linter.unusedSectionVars false in
/-- Finite leakage and arbitrary further selection preserve domination.
The premise is solely the old marginal bound before the new messages and
selection. No equality of real and witness Alice marginals is required. -/
theorem leakedOutput_domination
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (a : Z → C → F → M → X → ℝ)
    (ha : ∀ z c f m, AEStronglyMeasurable (a z c f m) μ)
    (ha0 : ∀ z c f m, ∀ᵐ x ∂μ, 0 ≤ a z c f m x)
    (ha1 : ∀ z c f m, ∀ᵐ x ∂μ, a z c f m x ≤ 1)
    (w : Z → C → X → HermitianTC E)
    (hwi : ∀ z c, Integrable (w z c) μ)
    (hwp : ∀ z c, ∀ᵐ x ∂μ, Positive (w z c x))
    (σ : C → HermitianTC E) (b : ℝ)
    (hdom : ∀ z c, operator (densityIntegral (w z c) μ) ≤ b • operator (σ c))
    (z : Z) (c : C) (f : F) (m : M) :
    operator (leakedOutput p a w μ z c f m) ≤
      (b * Fintype.card M) • operator (leakedReference p σ c f m) := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs := selectedDensity_marginal_le (ha z c f m) (ha0 z c f m)
    (ha1 z c f m) (hwi z c) (hwp z c)
  have hle := smul_le_smul_of_nonneg_left (hs.trans (hdom z c)) (hp f)
  change operator (p f • densityIntegral (selectedDensity (a z c f m) (w z c)) μ) ≤ _
  rw [map_smul]
  refine hle.trans_eq ?_
  simp only [leakedReference, map_smul, smul_smul]
  congr 1
  field_simp

/-- The exact fixed bit count, before privacy amplification. -/
theorem syndromeTag_card (m r : ℕ) :
    Fintype.card ((Fin m → Bool) × (Fin r → Bool)) = 2 ^ (m + r) := by
  simp [Fintype.card_prod, pow_add]

end CVQKD.Parallel.Reconciliation
