import CVQKD.Discrete.Protocol.Transform

/-! Transport of the actual weak quadratic form through arbitrary complex
coherent superpositions. No mixed-overlap assumptions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution
  CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ} (T : OpticalTilt)


open CVQKD.Parallel.SourceReplacement

def opticalRead (z : Records n) : PhysicalSpace n →L[ℂ] CanonicalCopy n :=
  (eveBra (opticalCoherent (recordAmplitude n z.1 z.2))).comp
    (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap

theorem OpticalTilt.rescale_integral (g : Records n → ℝ) :
    (∫ x : Outcome n, ∫ y : Outcome n, (T.u*T.v)^(2*n) * g (T.rescale (x,y))) =
      ∫ x : Outcome n, ∫ y : Outcome n, g (x,y) := by
  have he (x : Outcome n) : (∫ y : Outcome n, g (T.rescale (x,y))) =
      (T.v ^ (2*n))⁻¹ * ∫ y : Outcome n, g (T.u • x,y) := by
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Outcome n))
      (fun y => g (T.u • x,y)) T.v (hR := T.hv.le)
    rw [real_dimension, smul_eq_mul] at h
    exact h
  simp_rw [integral_const_mul, he]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Outcome n))
    (fun x => ∫ y : Outcome n, g (x,y)) T.u (hR := T.hu.le)
  rw [real_dimension, smul_eq_mul] at h
  rw [integral_const_mul, h, mul_pow]
  have hu := T.hu
  have hv := T.hv
  field_simp

theorem OpticalTilt.form_of_transport (ψ χ : PhysicalSpace n)
    (he : ∀ z : Records n, T.multiplier z • opticalRead (T.rescale z) ψ = opticalRead z χ) :
    twoModeForm T.s T.h T.a (physicalEveEquiv n ψ) = ‖χ‖ ^ 2 := by
  let v := physicalEveEquiv n ψ
  let w := physicalEveEquiv n χ
  have hi := integrable_tiltedMass T.hs T.hh v
  have ho := integrable_record_mass w
  have hq (z : Records n) : (T.u*T.v)^(2*n) * tiltedMass T.s T.h T.a v (T.rescale z) =
      ‖recordVector w z‖ ^ 2 := by
    change _ = ‖opticalRead z χ‖ ^ 2
    rw [← he z, norm_smul, mul_pow ‖T.multiplier z‖, T.multiplier_norm, mul_assoc]
    rfl
  have hr := T.rescale_integral (tiltedMass T.s T.h T.a v)
  simp_rw [hq] at hr
  rw [← integral_prod _ ho, ← integral_prod _ hi] at hr
  have hw := twoModeForm_zero T.h T.a w
  simp only [twoModeForm, tiltedMass, neg_zero, zero_mul, Real.exp_zero, one_mul] at hw
  change (Real.pi⁻¹) ^ (2*n) * (∫ z, tiltedMass T.s T.h T.a v z ∂volume.prod volume) = _
  rw [← hr, hw]
  exact congrArg (fun r : ℝ => r ^ 2) ((physicalEveEquiv n).norm_map χ)

theorem OpticalTilt.single_norm (hn : 0 < n) {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    ‖T.weight n X • normalizedCoherent n (T.F X)‖ ≤ 1 := by
  have he := T.form_of_transport (normalizedCoherent n X)
    (T.weight n X • normalizedCoherent n (T.F X)) (fun z => by
      rw [map_smul]
      exact T.retained hn z hX)
  have h := twoModeForm_le T.hs T.hh (physicalEveEquiv n (normalizedCoherent n X))
  rw [he, (physicalEveEquiv n).norm_map, normalizedCoherent_norm n hn X hX] at h
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp h

variable {μ : Measure ParameterMatrix}

theorem integrable_expansion (hn : 0 < n) (hb : ∀ᵐ X ∂μ, X ∈ matrixBall)
    {b : ParameterMatrix → ℂ} (hi : Integrable b μ) :
    Integrable (fun X => b X • normalizedCoherent n X) μ := by
  apply hi.norm.mono' (hi.aestronglyMeasurable.smul
    (coherent_measurable_ae hn id measurable_id hb))
  filter_upwards [hb] with X hX
  change ‖b X • normalizedCoherent n X‖ ≤ ‖b X‖
  rw [norm_smul, normalizedCoherent_norm n hn X hX, mul_one]

theorem OpticalTilt.integrable_image (hn : 0 < n) (hb : ∀ᵐ X ∂μ, X ∈ matrixBall)
    {b : ParameterMatrix → ℂ} (hi : Integrable b μ) :
    Integrable (fun X => (b X * T.weight n X) • normalizedCoherent n (T.F X)) μ := by
  have hw : Measurable (T.weight n) :=
    (Complex.continuous_ofReal.measurable.comp (T.D_measurable.sqrt.inv.pow_const n))
  apply hi.norm.mono' ((hi.aestronglyMeasurable.mul hw.aestronglyMeasurable).smul
    (coherent_measurable_ae hn T.F T.continuous.measurable (hb.mono (fun _ hx => T.image hx))))
  filter_upwards [hb] with X hX
  change ‖(b X * T.weight n X) • normalizedCoherent n (T.F X)‖ ≤ ‖b X‖
  rw [mul_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (T.single_norm hn hX)

theorem OpticalTilt.transform_superposition (hn : 0 < n) (hb : ∀ᵐ X ∂μ, X ∈ matrixBall)
    {b : ParameterMatrix → ℂ} (hi : Integrable b μ) :
    twoModeForm T.s T.h T.a (physicalEveEquiv n
      (∫ X, b X • normalizedCoherent n X ∂μ)) =
      ‖∫ X, (b X * T.weight n X) • normalizedCoherent n (T.F X) ∂μ‖ ^ 2 := by
  refine T.form_of_transport _ _ (fun z => ?_)
  have hf := integrable_expansion hn hb hi
  have hg := T.integrable_image hn hb hi
  rw [← (opticalRead (T.rescale z)).integral_comp_comm hf,
    ← (opticalRead z).integral_comp_comm hg, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [hb] with X hX
  rw [map_smul, map_smul, smul_comm, mul_smul]
  exact congrArg (fun w => b X • w) (T.retained hn z hX)

end CVQKD.Discrete
