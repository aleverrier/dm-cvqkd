import CVQKD.Discrete.Recovery.Spectator

/-! Integrability and the sharp constant on the completed spectator space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {m : ℕ}

/-- Restrict Tonelli to the countable set of nonzero input coordinates. -/
theorem countable_energy {κ A : Type*} [MeasurableSpace A] {μ : Measure A}
    (w : κ → ℝ≥0∞) (hw : ∑' k, w k ≠ ∞) (g : κ → A → ℝ≥0∞)
    (hg : ∀ k, AEMeasurable (g k) μ) (hz : ∀ k, w k = 0 → ∀ z, g k z = 0) :
    (∫⁻ z, ∑' k, g k z ∂μ) = ∑' k, ∫⁻ z, g k z ∂μ := by
  let S := Function.support w
  have : Countable S := (Summable.countable_support_ennreal hw).to_subtype
  have he (z : A) : ∑' k, g k z = ∑' k : S, g k.val z := by
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun k => g k z)
    exact fun k hk h => hk (hz k h z)
  simp_rw [he]
  rw [lintegral_tsum (f := fun k : S => g k.val) (fun k => hg k.val)]
  apply tsum_subtype_eq_of_support_subset (f := fun k => ∫⁻ z, g k z ∂μ)
  intro k hk h
  apply hk
  simp only [hz k h, lintegral_zero]

theorem mass_zero {G : Type*} [NormedAddCommGroup G] {x : G} (h : mass x = 0) : x = 0 := by
  have ht := le_antisymm (ENNReal.ofReal_eq_zero.mp h) (sq_nonneg ‖x‖)
  simpa using ht

theorem scalar_score_upper {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (v : Mode) :
    (∫⁻ x : ℂ, ENNReal.ofReal (Real.exp (-s * opticalScore h a x y) / Real.pi *
        ‖inner ℂ (oneModeCoherent x) v‖ ^ 2)) ≤
      ENNReal.ofReal ‖scoreEffect s h a y‖ * mass v := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_scalar_score hs hh a y v)
    (Filter.Eventually.of_forall (fun _ => by dsimp; positivity)),
    ← scoreEffect_diagonal hs hh, mass, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ _ := Complex.re_le_norm _
    _ ≤ _ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖scoreEffect s h a y‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((scoreEffect s h a y).le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem integrable_spectator_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (ψ : EveSpace (Occupation (Fin 1)) E) :
    Integrable (fun x : ℂ => Real.exp (-s * opticalScore h a x y) / Real.pi *
        ‖eveBra (oneModeCoherent x) ψ‖ ^ 2) := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  let v (k : κ) := eveCoordinate (b k) ψ
  let g (k : κ) (x : ℂ) := ENNReal.ofReal (Real.exp (-s * opticalScore h a x y) / Real.pi *
    ‖inner ℂ (oneModeCoherent x) (v k)‖ ^ 2)
  have he : ∑' k, mass (v k) = mass ψ := eveCoordinate_tsum_norm_sq b ψ
  have hr (x : ℂ) : ENNReal.ofReal (Real.exp (-s * opticalScore h a x y) / Real.pi *
      ‖eveBra (oneModeCoherent x) ψ‖ ^ 2) = ∑' k, g k x := by
    simp only [g, ENNReal.ofReal_mul (show 0 ≤ Real.exp (-s * opticalScore h a x y) / Real.pi
      by positivity), ENNReal.tsum_mul_left]
    rw [hilbertBasis_norm_sq_ofReal b]
    simp only [inner_eveBra]
    rfl
  have hc : Continuous (fun x : ℂ => Real.exp (-s * opticalScore h a x y) / Real.pi) := by
    unfold opticalScore
    fun_prop
  refine ⟨(hc.mul (((continuous_eveBra.comp continuous_oneModeCoherent).clm_apply
    continuous_const).norm.pow 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => by dsimp; positivity))]
  simp_rw [hr]
  rw [countable_energy (fun k => mass (v k)) (by rw [he]; exact ENNReal.ofReal_ne_top) g
    (fun k => (integrable_scalar_score hs hh a y (v k)).aemeasurable.ennreal_ofReal)
    (fun k hk x => by simp [g, mass_zero hk])]
  refine (ENNReal.tsum_le_tsum (fun k => scalar_score_upper hs hh a y (v k))).trans_lt ?_
  rw [ENNReal.tsum_mul_left, he]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Real-valued comparison for all spectator Hilbert spaces, including zero. -/
theorem spectator_comparison {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c)
    (hL : ‖(phasedMap s h a y q L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c)
    (ψ : EveSpace (Occupation (Fin 1)) E) :
    ∑ i, Real.exp (-s * opticalScore h a (q i) y) * ‖eveBra (sampleKet L i) ψ‖ ^ 2 ≤
      c * ∫ x : ℂ, Real.exp (-s * opticalScore h a x y) / Real.pi *
        ‖eveBra (oneModeCoherent x) ψ‖ ^ 2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc
    (integral_nonneg (fun _ => by positivity)))).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_mul hc,
    ofReal_integral_eq_lintegral_ofReal (integrable_spectator_score hs hh a y ψ)
      (Filter.Eventually.of_forall (fun _ => by dsimp; positivity))]
  simp only [div_eq_inv_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (show 0 ≤ Real.pi⁻¹ by positivity),
    ENNReal.ofReal_mul (mul_nonneg (show 0 ≤ Real.pi⁻¹ by positivity) (Real.exp_pos _).le)]
  exact spectator_score hs hh a y q L hc hL ψ

/-- The spectator introduces exactly zero loss. A nonzero space is needed
only for the converse, tested on a single product vector. -/
theorem spectator_score_iff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c) :
    (∀ ψ : EveSpace (Occupation (Fin 1)) E,
      ∑ i, Real.exp (-s * opticalScore h a (q i) y) * ‖eveBra (sampleKet L i) ψ‖ ^ 2 ≤
        c * ∫ x : ℂ, Real.exp (-s * opticalScore h a x y) / Real.pi *
          ‖eveBra (oneModeCoherent x) ψ‖ ^ 2) ↔
      ‖(phasedMap s h a y q L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c := by
  refine ⟨fun hb => (single_mode_score_iff hs hh a y q L hc).mp ?_,
    fun hL => spectator_comparison hs hh a y q L hc hL⟩
  intro v
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let u := (‖e‖⁻¹ : ℝ) • e
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  simpa only [eveBra_product, norm_smul, hu, mul_one, sampleKet_inner] using hb (eveProduct v u)

end CVQKD.Discrete
