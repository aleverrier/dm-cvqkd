import CVQKD.Discrete.OpticalScore
import CVQKD.Heterodyne.RetainedResolution

/-! Spectator extension of the optical row inequality. Finite partial sums over
an arbitrary Hilbert basis avoid a separability assumption on the spectator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {m : ℕ}

def mass {E : Type*} [NormedAddCommGroup E] (z : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z‖ ^ 2)

def scoreWeight (s h a : ℝ) (x y : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-s * opticalScore h a x y))

def piWeight : ℝ≥0∞ := ENNReal.ofReal (Real.pi)⁻¹

def sampleKet (L : Levels m →L[ℂ] Levels m) (i : Fin m) : Mode :=
  adjoint (L.comp (numberExtract m)) (unitLevel i)

theorem sampleKet_inner (L : Levels m →L[ℂ] Levels m) (i : Fin m) (v : Mode) :
    inner ℂ (sampleKet L i) v = L (numberExtract m v) i := by
  rw [sampleKet, adjoint_inner_left, comp_apply, unitLevel, EuclideanSpace.inner_single_left,
    map_one, one_mul]

theorem continuous_oneModeCoherent : Continuous oneModeCoherent := by
  have ha : Continuous oneModeAmplitude :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun _ => continuous_id))
  exact continuous_opticalCoherent.comp ha

theorem integrable_scalar_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (v : Mode) : Integrable (fun x : ℂ => Real.exp (-s * opticalScore h a x y) / Real.pi *
      ‖inner ℂ (oneModeCoherent x) v‖ ^ 2) := by
    apply (scoreEffect_integrable hs hh a y v v).re.congr
    filter_upwards with x
    dsimp
    rw [mul_assoc, ← inner_conj_symm v (oneModeCoherent x), Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem scalar_score_mass {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c)
    (hL : ‖(phasedMap s h a y q L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c) (v : Mode) :
    ∑ i, scoreWeight s h a (q i) y * mass (inner ℂ (sampleKet L i) v) ≤
      ENNReal.ofReal c * ∫⁻ x : ℂ, (piWeight * scoreWeight s h a x y) *
        mass (inner ℂ (oneModeCoherent x) v) := by
  have he := ENNReal.ofReal_le_ofReal ((single_mode_score_iff hs hh a y q L hc).mpr hL v)
  have hi := integrable_scalar_score hs hh a y v
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_mul hc,
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => by
      dsimp; positivity))] at he
  simp only [scoreWeight, mass, sampleKet_inner, piWeight]
  simp only [div_eq_inv_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (show 0 ≤ Real.pi⁻¹ by positivity),
    ENNReal.ofReal_mul (mul_nonneg (show 0 ≤ Real.pi⁻¹ by positivity) (Real.exp_pos _).le)] at he
  exact he

section Spectator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Lift a scalar domination, retaining the entire vector of each output.
The integral is nonnegative, so there is no undefined-integral convention. -/
theorem lift_mass {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X}
    (p : I → ℝ≥0∞) (u : I → E) (w : X → ℝ≥0∞) (v : X → E) (c : ℝ≥0∞)
    (hmeas : ∀ e : E, Measurable fun x => w x * mass (inner ℂ e (v x)))
    (hle : ∀ e : E, ∑ i, p i * mass (inner ℂ e (u i)) ≤
      c * ∫⁻ x, w x * mass (inner ℂ e (v x)) ∂μ) :
    ∑ i, p i * mass (u i) ≤ c * ∫⁻ x, w x * mass (v x) ∂μ := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  have hp (z : E) : mass z = ∑' k, mass (inner ℂ (b k) z) :=
    hilbertBasis_norm_sq_ofReal b z
  calc
    _ = ∑' k, ∑ i, p i * mass (inner ℂ (b k) (u i)) := by
      have hp' (i : I) := hp (u i)
      simp_rw [hp', ← ENNReal.tsum_mul_left]
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f := fun i k => p i * mass (inner ℂ (b k) (u i))))
    _ ≤ ∑' k, c * ∫⁻ x, w x * mass (inner ℂ (b k) (v x)) ∂μ :=
      ENNReal.tsum_le_tsum (fun k => hle (b k))
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul_right
      apply ENNReal.summable.tsum_le_of_sum_le
      intro t
      rw [← lintegral_finsetSum t (fun k _ => hmeas (b k))]
      apply lintegral_mono
      intro x
      dsimp only
      rw [← Finset.mul_sum, hp (v x)]
      exact mul_le_mul_right (ENNReal.sum_le_tsum _) _

/-- Fixed complex outcome, with a completely arbitrary spectator Hilbert
space. No condition on the Schmidt rank or the support of the input. -/
theorem spectator_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c)
    (hL : ‖(phasedMap s h a y q L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c)
    (ψ : EveSpace (Occupation (Fin 1)) E) :
    ∑ i, scoreWeight s h a (q i) y * mass (eveBra (sampleKet L i) ψ) ≤
      ENNReal.ofReal c * ∫⁻ x : ℂ, (piWeight * scoreWeight s h a x y) *
        mass (eveBra (oneModeCoherent x) ψ) := by
  apply lift_mass
  · intro e
    simp only [inner_eveBra, mass, scoreWeight]
    refine (measurable_const.mul (Continuous.measurable (f := fun x : ℂ =>
      Real.exp (-s * opticalScore h a x y)) ?_).ennreal_ofReal).mul
      ((continuous_oneModeCoherent.inner continuous_const).norm.pow 2).measurable.ennreal_ofReal
    unfold opticalScore
    fun_prop
  · intro e
    simp only [inner_eveBra]
    exact scalar_score_mass hs hh a y q L hc hL _

end Spectator
end CVQKD.Discrete
