import CVQKD.Discrete.Recovery.RecordKets
import CVQKD.Discrete.Recovery.Instrument
import CVQKD.Discrete.Recovery.SharpSpectator

/-! The continuous quadratic form and its normalization, including s = 0. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem scalar_resolution (v : Space (ABModes n)) :
    (∫⁻ z : Outcome n × Outcome n, mass (opticalAmplitude v (recordAmplitude n z.1 z.2))
      ∂volume.prod volume) = ENNReal.ofReal (Real.pi ^ (2 * n)) * mass v := by
  unfold mass
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_recorded_opticalAmplitude_norm_sq n v)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _), integral_recorded_opticalAmplitude_norm_sq,
    ENNReal.ofReal_mul (by positivity)]

/-- A single vector occupies at most countably many spectator coordinates,
even when the full Hilbert basis is uncountable. -/
theorem record_resolution (ψ : Joint n H) :
    (∫⁻ z, mass (recordVector ψ z) ∂volume.prod volume) =
      ENNReal.ofReal (Real.pi ^ (2 * n) * ‖ψ‖ ^ 2) := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  let v (k : κ) := eveCoordinate (b k) ψ
  let g (k : κ) (z : Outcome n × Outcome n) :=
    mass (opticalAmplitude (v k) (recordAmplitude n z.1 z.2))
  have he : ∑' k, mass (v k) = mass ψ := eveCoordinate_tsum_norm_sq b ψ
  have hr (z : Outcome n × Outcome n) : mass (recordVector ψ z) = ∑' k, g k z := by
    rw [mass, hilbertBasis_norm_sq_ofReal b]
    simp only [recordVector, inner_eveBra]
    rfl
  simp_rw [hr]
  rw [countable_energy (fun k => mass (v k)) (by rw [he]; exact ENNReal.ofReal_ne_top)
    g _ _]
  · simp_rw [show ∀ k, (∫⁻ z, g k z ∂volume.prod volume) =
        ENNReal.ofReal (Real.pi ^ (2 * n)) * mass (v k) from fun k => scalar_resolution (v k)]
    rw [ENNReal.tsum_mul_left, he, ENNReal.ofReal_mul (by positivity)]
    rfl
  · intro k
    exact (integrable_recorded_opticalAmplitude_norm_sq n (v k)).aemeasurable.ennreal_ofReal
  · intro k hk z
    simp [g, mass_zero hk, opticalAmplitude, mass]

theorem integrable_record_mass (ψ : Joint n H) :
    Integrable (fun z => ‖recordVector ψ z‖ ^ 2) (volume.prod volume) := by
  refine ⟨((continuous_recordVector ψ).norm.pow 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).mpr ?_⟩
  exact (record_resolution ψ).trans_lt ENNReal.ofReal_lt_top

def jointScore (h a : ℝ) (z : Outcome n × Outcome n) : ℝ :=
  h * ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - 2 * a * (inner ℂ z.1 z.2).re

theorem jointScore_nonneg {h a : ℝ} (ha : a ^ 2 ≤ h) (z : Outcome n × Outcome n) :
    0 ≤ jointScore h a z := by
  have hb := sq_nonneg ‖(a : ℂ) • z.1 - z.2‖
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hb
  change 0 ≤ a ^ 2 * ‖z.1‖ ^ 2 - 2 * ((a : ℂ) * inner ℂ z.1 z.2).re + ‖z.2‖ ^ 2 at hb
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hb
  unfold jointScore
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖z.1‖)]

def tiltedMass (s h a : ℝ) (ψ : Joint n H) (z : Outcome n × Outcome n) : ℝ :=
  Real.exp (-s * jointScore h a z) * ‖recordVector ψ z‖ ^ 2

/-- Weak quadratic form of the tensor product of the tilted two-mode
heterodyne effects, including both normalizing factors per mode pair. -/
def twoModeForm (s h a : ℝ) (ψ : Joint n H) : ℝ :=
  (Real.pi⁻¹) ^ (2 * n) * ∫ z, tiltedMass s h a ψ z ∂volume.prod volume

theorem tiltedMass_le {s h a : ℝ} (hs : 0 ≤ s) (ha : a ^ 2 ≤ h) (ψ : Joint n H)
    (z : Outcome n × Outcome n) : tiltedMass s h a ψ z ≤ ‖recordVector ψ z‖ ^ 2 :=
  mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (jointScore_nonneg ha z)))

theorem continuous_jointScore (h a : ℝ) :
    Continuous (jointScore (n := n) h a) := by
  unfold jointScore
  fun_prop

theorem integrable_tiltedMass {s h a : ℝ} (hs : 0 ≤ s) (ha : a ^ 2 ≤ h) (ψ : Joint n H) :
    Integrable (tiltedMass s h a ψ) (volume.prod volume) := by
  have hc : Continuous (tiltedMass s h a ψ) :=
    (continuous_const.mul (continuous_jointScore h a)).rexp.mul
      ((continuous_recordVector ψ).norm.pow 2)
  apply (integrable_record_mass ψ).mono' hc.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tiltedMass s h a ψ z by
    unfold tiltedMass; positivity)]
  exact tiltedMass_le hs ha ψ z

theorem twoModeForm_zero (h a : ℝ) (ψ : Joint n H) :
    twoModeForm 0 h a ψ = ‖ψ‖ ^ 2 := by
  have he := record_resolution ψ
  unfold mass at he
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_record_mass ψ)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (by positivity)] at hr
  simp only [twoModeForm, tiltedMass, neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [hr, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), one_mul]

theorem twoModeForm_le {s h a : ℝ} (hs : 0 ≤ s) (ha : a ^ 2 ≤ h) (ψ : Joint n H) :
    twoModeForm s h a ψ ≤ ‖ψ‖ ^ 2 := by
  refine le_trans ?_ (twoModeForm_zero h a ψ).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono (integrable_tiltedMass hs ha ψ) (integrable_tiltedMass le_rfl ha ψ)
  intro z
  exact (tiltedMass_le hs ha ψ z).trans_eq (by simp [tiltedMass])

def upperDensity (s h a : ℝ) (ψ : Joint n H) (R : H →L[ℂ] H)
    (z : Outcome n × Outcome n) : ℝ≥0∞ :=
  fieldPrice s h a (WithLp.ofLp z.2) (WithLp.ofLp z.1) * mass (R (recordVector ψ z))

theorem measurable_upperDensity (s h a : ℝ) (ψ : Joint n H) (R : H →L[ℂ] H) :
    Measurable (upperDensity s h a ψ R) := by
  unfold upperDensity
  simp only [fieldPrice_formula, mass]
  exact (measurable_const.mul
    ((continuous_const.mul (continuous_jointScore h a)).rexp.measurable.ennreal_ofReal)).mul
      ((R.continuous.comp (continuous_recordVector ψ)).norm.pow 2).measurable.ennreal_ofReal

theorem upperDensity_integral {s h a : ℝ} (hs : 0 ≤ s) (ha : a ^ 2 ≤ h) (ψ : Joint n H) :
    (∫⁻ z, upperDensity s h a ψ (ContinuousLinearMap.id ℂ H) z ∂volume.prod volume) =
      ENNReal.ofReal ((Real.pi⁻¹) ^ n * ∫ z, tiltedMass s h a ψ z ∂volume.prod volume) := by
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
    (integrable_tiltedMass hs ha ψ) (Filter.Eventually.of_forall fun _ => by
      change 0 ≤ tiltedMass _ _ _ _ _; unfold tiltedMass; positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [upperDensity, fieldPrice_formula, tiltedMass, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow (by positivity), mul_assoc]
  rfl

theorem rotate_integral (U : ModeUnitary n) {f : Outcome n × Outcome n → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y : Outcome n, ∫⁻ x : Outcome n, f (recordAction n U (x,y))) =
      ∫⁻ z, f z ∂volume.prod volume := by
  have hp := recordAction_measurePreserving n U
  exact (lintegral_prod_symm (μ := volume) (ν := volume) (fun z => f (recordAction n U z))
    (hf.comp hp.measurable).aemeasurable).symm.trans (hp.lintegral_comp hf)

end CVQKD.Discrete
