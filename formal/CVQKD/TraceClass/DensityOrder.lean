import CVQKD.TraceClass.PositiveIntegral

/-! Operator order and finite sums for the actual positive density integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
namespace CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X H G J : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem operator_le_iff_positive_sub (T S : HermitianTC H) :
    operator T ≤ operator S ↔ Positive (S - T) := by
  rw [Positive, map_sub, ← nonneg_iff_isPositive, sub_nonneg]

theorem positiveMap_operator_mono (Φ : HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ T, Positive T → Positive (Φ T)) {T S : HermitianTC H}
    (hTS : operator T ≤ operator S) : operator (Φ T) ≤ operator (Φ S) := by
  rw [operator_le_iff_positive_sub]
  rw [← map_sub]
  exact hΦ (S - T) ((operator_le_iff_positive_sub T S).mp hTS)

theorem densityIntegral_operator_mono [SeparableSpace H] {f g : X → HermitianTC H}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) (hgp : ∀ᵐ x ∂μ, Positive (g x))
    (hfg : ∀ᵐ x ∂μ, operator (f x) ≤ operator (g x)) :
    operator (densityIntegral f μ) ≤ operator (densityIntegral g μ) := by
  rw [densityIntegral_operator hf hfp, densityIntegral_operator hg hgp]
  exact integral_mono_ae (ambient_integrable hf) (ambient_integrable hg) hfg

theorem densityIntegral_finset_sum [SeparableSpace H] (s : Finset J)
    (f : J → X → HermitianTC H) (hf : ∀ j ∈ s, Integrable (f j) μ)
    (hp : ∀ j ∈ s, ∀ᵐ x ∂μ, Positive (f j x)) :
    densityIntegral (fun x => ∑ j ∈ s, f j x) μ = ∑ j ∈ s, densityIntegral (f j) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply operator_injective
      simp only [Finset.sum_empty, map_zero]
      rw [densityIntegral_operator (f := fun _ : X => (0 : HermitianTC H))
        (integrable_zero X (HermitianTC H) μ)
        (Filter.Eventually.of_forall (fun _ => by exact ContinuousLinearMap.isPositive_zero))]
      simp [ambientIntegral]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [densityIntegral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
        (hp a (Finset.mem_insert_self a s))]
      · rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hp j (Finset.mem_insert_of_mem hj))]
      · have hps : ∀ᵐ x ∂μ, ∀ j ∈ s, Positive (f j x) :=
          (ae_ball_iff s.finite_toSet.countable).mpr (fun j hj => hp j (Finset.mem_insert_of_mem hj))
        filter_upwards [hps] with x hx
        unfold Positive
        rw [map_sum]
        exact ContinuousLinearMap.isPositive_sum s hx

end CVQKD.TraceClass.HermitianTC
