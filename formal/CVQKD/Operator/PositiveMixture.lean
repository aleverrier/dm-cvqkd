import CVQKD.Operator.PositiveTrace
import Mathlib.MeasureTheory.Function.L2Space

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory
namespace CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
@[fun_prop] theorem continuous_rankOne_self :
    Continuous (fun x : H => InnerProductSpace.rankOne ℂ x x) := by
  simp_rw [InnerProductSpace.rankOne_def]
  exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
    (innerSL ℂ).continuous).clm_apply continuous_id

omit [CompleteSpace H] in
theorem aestronglyMeasurable_rankOne {ψ : X → H} (hψ : AEStronglyMeasurable ψ μ) :
    AEStronglyMeasurable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ :=
  continuous_rankOne_self.comp_aestronglyMeasurable hψ

omit [CompleteSpace H] in
theorem integrable_rankOne_of_norm_one [IsFiniteMeasure μ] {ψ : X → H}
    (hψ : AEStronglyMeasurable ψ μ) (hnorm : ∀ᵐ x ∂μ, ‖ψ x‖ = 1) :
    Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ := by
  apply (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_rankOne hψ)
  filter_upwards [hnorm] with x hx
  simp [hx]

omit [CompleteSpace H] in
theorem integrable_rankOne_matrixElement {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u v : H) :
    Integrable (fun x => inner ℂ u (ψ x) * inner ℂ (ψ x) v) μ := by
  have h := ((ContinuousLinearMap.apply ℂ H v).integrable_comp hi).const_inner (𝕜 := ℂ) u
  convert h using 1
  funext x
  simp [InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm]

theorem inner_rankOne_integral {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u v : H) :
    inner ℂ u ((∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) v) =
      ∫ x, inner ℂ u (ψ x) * inner ℂ (ψ x) v ∂μ := by
  rw [ContinuousLinearMap.integral_apply hi,
    ← integral_inner (𝕜 := ℂ) (show Integrable (fun x => (InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) v) μ from (ContinuousLinearMap.apply ℂ H v).integrable_comp hi)]
  simp [InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm]

theorem diagonal_rankOne_integral {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u : H) :
    (inner ℂ u ((∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) u)).re =
      ∫ x, ‖inner ℂ u (ψ x)‖ ^ 2 ∂μ := by
  rw [inner_rankOne_integral hi]
  have heq : (fun x => inner ℂ u (ψ x) * inner ℂ (ψ x) u) =
      (fun x => ((‖inner ℂ u (ψ x)‖ ^ 2 : ℝ) : ℂ)) := by
    funext x
    rw [← inner_conj_symm (ψ x) u, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq, integral_complex_ofReal, Complex.ofReal_re]

omit [CompleteSpace H] in
theorem integrable_diagonal_rankOne {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u : H) :
    Integrable (fun x => ‖inner ℂ u (ψ x)‖ ^ 2) μ := by
  have h := (((ContinuousLinearMap.apply ℂ H u).integrable_comp hi).const_inner (𝕜 := ℂ) u).re
  convert h using 1
  funext x
  dsimp
  rw [inner_smul_right,
    ← inner_conj_symm (ψ x) u, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]


theorem complex_diagonal_rankOne_integral {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u : H) :
    inner ℂ u ((∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) u) =
      ((∫ x, ‖inner ℂ u (ψ x)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [inner_rankOne_integral hi, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [← inner_conj_symm (ψ x) u, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem isPositive_rankOne_integral {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) :
    (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro u
  rw [← inner_conj_symm _ u, complex_diagonal_rankOne_integral hi u]
  simp only [Complex.conj_ofReal]
  exact ⟨rfl, integral_nonneg (fun _ => sq_nonneg _)⟩

theorem trace_rankOne_integral_le_mass [IsFiniteMeasure μ] {ψ : X → H}
    (hψ : AEStronglyMeasurable ψ μ) (hnorm : ∀ᵐ x ∂μ, ‖ψ x‖ = 1) :
    positiveOperatorTrace (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) ≤ μ Set.univ := by
  have hi := integrable_rankOne_of_norm_one hψ hnorm
  apply positiveOperatorTrace_le
  intro m v hv
  simp_rw [diagonal_rankOne_integral hi]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (fun _ => sq_nonneg _)),
    ← integral_finsetSum _ (fun i _ => integrable_diagonal_rankOne hi (v i))]
  calc
    _ ≤ ENNReal.ofReal (∫ _ : X, (1 : ℝ) ∂μ) := by
      apply ENNReal.ofReal_le_ofReal
      apply integral_mono_ae (integrable_finsetSum _ (fun i _ => integrable_diagonal_rankOne hi (v i)))
        (integrable_const _)
      filter_upwards [hnorm] with x hx
      simpa [hx] using hv.sum_inner_products_le (s := Finset.univ) (ψ x)
    _ = μ Set.univ := by simp

omit [CompleteSpace H] in
theorem hilbertBasis_tsum_norm_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) x‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hs := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  have hterm (i : ι) : (inner ℂ x (b i) * inner ℂ (b i) x).re = ‖inner ℂ (b i) x‖ ^ 2 := by
    rw [← inner_conj_symm x (b i), RCLike.conj_mul]
    norm_cast
  simp_rw [hterm] at hs
  have he : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [he] at hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]

theorem trace_rankOne_integral_eq_mass {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ H) [IsFiniteMeasure μ] {ψ : X → H}
    (hψ : AEStronglyMeasurable ψ μ) (hnorm : ∀ᵐ x ∂μ, ‖ψ x‖ = 1) :
    positiveOperatorTrace (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) = μ Set.univ := by
  have hi := integrable_rankOne_of_norm_one hψ hnorm
  apply le_antisymm (trace_rankOne_integral_le_mass hψ hnorm)
  calc
    μ Set.univ = ∫⁻ x, ENNReal.ofReal (‖ψ x‖ ^ 2) ∂μ := by
      symm
      trans ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ
      · apply lintegral_congr_ae
        filter_upwards [hnorm] with x hx
        simp [hx]
      · simp
    _ = ∫⁻ x, ∑' i, ENNReal.ofReal (‖inner ℂ (b i) (ψ x)‖ ^ 2) ∂μ := by
      simp_rw [hilbertBasis_tsum_norm_sq]
    _ = ∑' i, ∫⁻ x, ENNReal.ofReal (‖inner ℂ (b i) (ψ x)‖ ^ 2) ∂μ := by
      exact lintegral_tsum (fun i => (integrable_diagonal_rankOne hi (b i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    _ = ∑' i, ENNReal.ofReal (inner ℂ (b i) ((∫ x,
        InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) (b i))).re := by
      apply tsum_congr
      intro i
      rw [diagonal_rankOne_integral hi,
        ofReal_integral_eq_lintegral_ofReal (integrable_diagonal_rankOne hi (b i))
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    _ ≤ _ := orthonormal_tsum_diagonal_le_trace _ b b.orthonormal

end CVQKD.Operator
