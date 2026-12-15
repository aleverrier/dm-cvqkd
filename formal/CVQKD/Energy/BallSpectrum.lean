import CVQKD.Energy.BallMoments

/-! Full ambient occupation-space assembly of the actual heterodyne ball.
Every matrix element is identified; the high-energy order bound is proved
on arbitrary completed vectors by the summable occupation inner product. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open MeasureTheory
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

theorem ballEffect_occupation_matrix {R : ℝ} (hR : 0 ≤ R) (d e : Occupation M) :
    inner ℂ (occupationKet e) (ballEffect M R (occupationKet d)) =
      if d = e then (photonBallTail (Fintype.card M) d.degree R : ℂ) else 0 := by
  calc
    _ = ∫ α in amplitudeBall M R, conj (opticalCoeff α d) * opticalCoeff α e
        ∂opticalMeasure M := by
      rw [ballEffect_inner hR]
      apply integral_congr_ae
      filter_upwards with α
      simp only [occupationKet_inner_vector, opticalCoherent_apply,
        opticalCoherent_inner_occupationKet, mul_comm]
    _ = _ := integral_ball_opticalCoeff_inner_opticalMeasure d e R

theorem ballEffect_occupationKet {R : ℝ} (hR : 0 ≤ R) (d : Occupation M) :
    ballEffect M R (occupationKet d) =
      (photonBallTail (Fintype.card M) d.degree R : ℂ) • occupationKet d := by
  apply lp.ext
  funext e
  rw [← occupationKet_inner_vector, ballEffect_occupation_matrix hR]
  simp only [lp.coeFn_smul, Pi.smul_apply, occupationKet_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, eq_comm]

/-- The actual effect on every full-Fock vector, not only finite sums. -/
theorem ballEffect_apply {R : ℝ} (hR : 0 ≤ R) (v : Space M) (d : Occupation M) :
    ballEffect M R v d = (photonBallTail (Fintype.card M) d.degree R : ℂ) * v d := by
  rw [← occupationKet_inner_vector,
    ← (ballEffect_positive hR).inner_left_eq_inner_right,
    ballEffect_occupationKet hR, inner_smul_left,
    occupationKet_inner_vector, Complex.conj_ofReal]

/-- Exact scalar action on every physical total-photon sector. -/
theorem ballEffect_sector {R : ℝ} (hR : 0 ≤ R) (L : ℕ) (v : Space M)
    (hv : ∀ d : Occupation M, d.degree ≠ L → v d = 0) :
    ballEffect M R v = (photonBallTail (Fintype.card M) L R : ℂ) • v := by
  apply lp.ext
  funext d
  rw [ballEffect_apply hR]
  change _ = (photonBallTail (Fintype.card M) L R : ℂ) * v d
  by_cases hd : d.degree = L
  · rw [hd]
  · rw [hv d hd, mul_zero, mul_zero]

omit [Nonempty M] [Fintype M] [DecidableEq M] in
theorem photonCutoff_apply (K : ℕ) (v : Space M) (d : Occupation M) :
    photonCutoff M K v d = if d.degree ≤ K then v d else 0 := by
  simp only [CVQKD.Purification.photonCutoff, occupationProjection_apply]

omit [Nonempty M] [Fintype M] [DecidableEq M] in
theorem photonCutoff_adjoint (K : ℕ) : (photonCutoff M K).adjoint = photonCutoff M K :=
  (show (photonCutoff M K).IsSymmetric from
    occupationProjection_selfAdjoint (fun d : Occupation M => d.degree ≤ K)).clm_adjoint_eq

omit [Nonempty M] [Fintype M] [DecidableEq M] in
theorem photonComplement_adjoint (K : ℕ) :
    (1 - photonCutoff M K).adjoint = 1 - photonCutoff M K := by
  rw [map_sub, adjoint_one, photonCutoff_adjoint]

theorem highBallDifference_apply (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (v : Space M) (d : Occupation M) :
    ((photonBallTail (Fintype.card M) (K + 1) R • (1 - photonCutoff M K) -
      sandwich (1 - photonCutoff M K) (ballEffect M R) : Space M →L[ℂ] Space M) v) d =
      if d.degree ≤ K then 0 else
        ((photonBallTail (Fintype.card M) (K + 1) R -
          photonBallTail (Fintype.card M) d.degree R : ℝ) : ℂ) * v d := by
  simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, sandwich, photonComplement_adjoint, comp_apply,
    ballEffect_apply hR, photonCutoff_apply, Complex.real_smul]
  by_cases hd : d.degree ≤ K <;> simp only [hd, if_true, if_false, sub_self, sub_zero,
    mul_zero, Complex.ofReal_sub]
  ring

/-- Ambient high-energy order bound, assembled over all occupations.
The first discarded degree is `K+1`. -/
theorem ballEffect_high_energy (K : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    sandwich (1 - photonCutoff M K) (ballEffect M R) ≤
      photonBallTail (Fintype.card M) (K + 1) R • (1 - photonCutoff M K) := by
  apply (ContinuousLinearMap.le_def _ _).mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  have hP : IsSelfAdjoint (1 - photonCutoff M K) :=
    photonComplement_adjoint K
  refine ⟨((show IsSelfAdjoint (photonBallTail (Fintype.card M) (K + 1) R) from rfl).smul hP).sub
    (sandwich_positive (1 - photonCutoff M K) (ballEffect_positive hR)).isSelfAdjoint, ?_⟩
  intro v
  change 0 ≤ (inner ℂ
    ((photonBallTail (Fintype.card M) (K + 1) R • (1 - photonCutoff M K) -
      sandwich (1 - photonCutoff M K) (ballEffect M R) : Space M →L[ℂ] Space M) v) v).re
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
  apply tsum_nonneg
  intro d
  rw [highBallDifference_apply K hR]
  by_cases hd : d.degree ≤ K
  · simp only [if_pos hd, inner_zero_left, Complex.zero_re, le_refl]
  · rw [if_neg hd]
    have hc : 0 ≤ photonBallTail (Fintype.card M) (K + 1) R -
        photonBallTail (Fintype.card M) d.degree R :=
      sub_nonneg.mpr (photonBallTail_antitone (Fintype.card_pos_iff.mpr inferInstance) hR
        (show K + 1 ≤ d.degree by omega))
    have hi (c : ℝ) (z : ℂ) : (inner ℂ ((c : ℂ) * z) z).re = c * ‖z‖ ^ 2 := by
      change (inner ℂ ((c : ℂ) • z) z).re = _
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      change ((c : ℂ) * (‖z‖ : ℂ) ^ 2).re = c * ‖z‖ ^ 2
      norm_cast
    rw [hi]
    exact mul_nonneg hc (sq_nonneg _)

end CVQKD.Energy
