import CVQKD.Purification.FiniteConvexity
import CVQKD.Purification.HaarMeasure
import QuantumInfo.Channels.Unbundled
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Set MeasureTheory Matrix
namespace CVQKD.Purification
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Conjugation as a point in the finite-dimensional space of linear channels. -/
def unitaryConjugation (V : Matrix.unitaryGroup I ℂ) :
    Matrix I I ℂ →L[ℂ] Matrix I I ℂ :=
  ((ContinuousLinearMap.mul ℂ (Matrix I I ℂ)).flip V.valᴴ).comp
    (ContinuousLinearMap.mul ℂ (Matrix I I ℂ) V.val)

@[simp] theorem unitaryConjugation_apply (V : Matrix.unitaryGroup I ℂ) (M : Matrix I I ℂ) :
    unitaryConjugation V M = V.val * M * V.valᴴ := rfl

theorem continuous_unitaryConjugation : Continuous (unitaryConjugation (I := I)) := by
  exact (((ContinuousLinearMap.mul ℂ (Matrix I I ℂ)).flip.continuous).comp
    continuous_subtype_val.star).clm_comp
      ((ContinuousLinearMap.mul ℂ (Matrix I I ℂ)).continuous.comp continuous_subtype_val)

theorem unitaryConjugation_trace (V : Matrix.unitaryGroup I ℂ) (M : Matrix I I ℂ) :
    (unitaryConjugation V M).trace = M.trace := by
  have hV : V.valᴴ * V.val = 1 := V.property.1
  rw [unitaryConjugation_apply, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (W : G →* Matrix.unitaryGroup I ℂ)

/-- The Haar twirl; the general measure parameter is specialized to the full
unitary-group probability Haar measure in the physical construction. -/
def haarTwirl : Matrix I I ℂ →L[ℂ] Matrix I I ℂ :=
  ∫ U, unitaryConjugation (W U) ∂μ

theorem integrable_unitaryConjugation (hW : Continuous W) :
    Integrable (fun U => unitaryConjugation (W U)) μ := by
  convert! Continuous.integrable_of_hasCompactSupport (μ := μ)
    (f := fun U : G => unitaryConjugation (W U))
    (by convert! continuous_unitaryConjugation.comp hW using 1)
    (HasCompactSupport.of_compactSpace _) using 1

theorem haarTwirl_apply (hW : Continuous W) (M : Matrix I I ℂ) :
    haarTwirl μ W M = ∫ U, (W U).val * M * (W U).valᴴ ∂μ :=
  ContinuousLinearMap.integral_apply (integrable_unitaryConjugation μ W hW) M

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem haarTwirl_uniform_finite (hW : Continuous W) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (U : Fin m → G) (p : Fin m → ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      ∀ M : Matrix I I ℂ,
        haarTwirl μ W M = ∑ j, p j • ((W (U j)).val * M * (W (U j)).valᴴ) := by
  obtain ⟨m, hm, U, p, hp, hp1, heq⟩ :=
    continuous_integral_eq_finite_average μ (fun U => unitaryConjugation (W U))
      (by convert! continuous_unitaryConjugation.comp hW using 1)
  refine ⟨m, hm, U, p, hp, hp1, fun M => ?_⟩
  change (∫ U, unitaryConjugation (W U) ∂μ) M = _
  rw [heq]
  simp only [_root_.sum_apply, _root_.smul_apply,
    unitaryConjugation_apply]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem haarTwirl_completelyPositive (hW : Continuous W) :
    MatrixMap.IsCompletelyPositive (haarTwirl μ W).toLinearMap := by
  obtain ⟨m, _, U, p, hp, _, heq⟩ := haarTwirl_uniform_finite μ W hW
  have hlin : (haarTwirl μ W).toLinearMap =
      ∑ j, (p j : ℂ) • MatrixMap.conj (W (U j)).val := by
    ext M : 1
    simpa only [ContinuousLinearMap.coe_coe, LinearMap.sum_apply, LinearMap.smul_apply,
      MatrixMap.conj_apply, Complex.coe_smul] using heq M
  rw [hlin]
  exact MatrixMap.IsCompletelyPositive_sum _ fun j =>
    (MatrixMap.conj_isCompletelyPositive (W (U j)).val).smul (by exact_mod_cast hp j)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem haarTwirl_positive (hW : Continuous W) {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    (haarTwirl μ W M).PosSemidef :=
  (haarTwirl_completelyPositive μ W hW).IsPositive hM

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem haarTwirl_trace (hW : Continuous W) (M : Matrix I I ℂ) :
    (haarTwirl μ W M).trace = M.trace := by
  obtain ⟨m, _, U, p, _, hp1, heq⟩ := haarTwirl_uniform_finite μ W hW
  rw [heq M, Matrix.trace_sum]
  simp only [Matrix.trace_smul, ← unitaryConjugation_apply, unitaryConjugation_trace,
    ← Finset.sum_smul, hp1, one_smul]

theorem unitaryConjugation_mul (V V' : Matrix.unitaryGroup I ℂ) :
    unitaryConjugation (V * V') = (unitaryConjugation V).comp (unitaryConjugation V') := by
  ext M : 1
  change (V.val * V'.val) * M * (V.val * V'.val)ᴴ = V.val * (V'.val * M * V'.valᴴ) * V.valᴴ
  rw [Matrix.conjTranspose_mul]
  noncomm_ring

theorem haarTwirl_invariant [μ.IsMulLeftInvariant] (hW : Continuous W)
    (V : G) (M : Matrix I I ℂ) :
    (W V).val * haarTwirl μ W M * (W V).valᴴ = haarTwirl μ W M := by
  change unitaryConjugation (W V) (haarTwirl μ W M) = _
  conv_lhs => rw [haarTwirl_apply μ W hW]
  have hi : Integrable (fun U => (W U).val * M * (W U).valᴴ) μ :=
    ((ContinuousLinearMap.apply ℂ (Matrix I I ℂ) M).integrable_comp
      (integrable_unitaryConjugation μ W hW))
  rw [← (unitaryConjugation (W V)).integral_comp_comm hi]
  calc
    _ = ∫ U, unitaryConjugation (W (V * U)) M ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun U => by
        change unitaryConjugation (W V) (unitaryConjugation (W U) M) =
          unitaryConjugation (W (V * U)) M
        rw [map_mul, unitaryConjugation_mul]
        rfl
    _ = ∫ U, unitaryConjugation (W U) M ∂μ :=
      integral_mul_left_eq_self (μ := μ) (fun U => unitaryConjugation (W U) M) V
    _ = haarTwirl μ W M := (haarTwirl_apply μ W hW M).symm

end CVQKD.Purification
