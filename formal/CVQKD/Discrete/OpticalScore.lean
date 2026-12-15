import CVQKD.Discrete.InverseRow
import CVQKD.Discrete.CreationFactor

/-! The displaced single-mode inverse and the optimal comparison for a fixed
complex record. All label maps act on the extracted coefficients only. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

open ContinuousLinearMap

theorem integrable_tilt_inner {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (u v : Mode) :
    Integrable (fun x : ℂ => (tiltDensity d w g x : ℂ) * inner ℂ u (oneModeCoherent x) *
      inner ℂ (oneModeCoherent x) v) := by
  rcases hd with h | ⟨rfl, rfl⟩
  · apply (Operator.integrable_rankOne_matrixElement (integrable_tiltRank h w g) u v).congr
    filter_upwards with x
    rw [tiltKet, inner_smul_right, inner_smul_left, Complex.conj_ofReal, mul_mul_mul_comm,
      ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (tiltDensity_pos _ _ _ _).le, mul_assoc]
  · have hi : Integrable (fun x : ℂ =>
        inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v) := by
      apply (oneCopyAliceCoordinates_measurePreserving.integrable_comp_emb
        oneCopyAliceCoordinates.measurableEmbedding).mp
      simpa only [Function.comp_def, oneModeCoherent, oneCopyAliceCoordinates_apply,
        oneModeAmplitude_eq, opticalAmplitude, inner_conj_symm] using
          integrable_opticalAmplitude_inner_volume u v
    apply (hi.const_mul ((Real.exp (-g) / Real.pi : ℝ) : ℂ)).congr
    filter_upwards with x
    simp [tiltDensity, logTilt, mul_assoc]

def opticalScore (h a : ℝ) (x y : ℂ) : ℝ :=
  h * ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * a * (conj x * y).re

def scoreShift (s a : ℝ) (y : ℂ) : ℂ := (s : ℂ) * a * y

theorem score_valid {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ) :
    ValidTilt (1 + s * h) (scoreShift s a y) := by
  rcases hs.eq_or_lt with he | hp
  · subst s
    exact Or.inr (by simp [scoreShift])
  · exact Or.inl (lt_add_of_pos_right _ (mul_pos hp hh))

theorem score_density (s h a : ℝ) (y x : ℂ) :
    tiltDensity (1 + s * h) (scoreShift s a y) (s * ‖y‖ ^ 2) x =
      Real.exp (-s * opticalScore h a x y) / Real.pi := by
  unfold tiltDensity logTilt scoreShift opticalScore
  congr 2
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

def scoreEffect (s h a : ℝ) (y : ℂ) : Mode →L[ℂ] Mode :=
  tiltEffect (1 + s * h) (scoreShift s a y) (s * ‖y‖ ^ 2)

theorem scoreEffect_integrable {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (u v : Mode) : Integrable (fun x : ℂ =>
      ((Real.exp (-s * opticalScore h a x y) / Real.pi : ℝ) : ℂ) *
        inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v) := by
  apply (integrable_tilt_inner (score_valid hs hh a y) (s * ‖y‖ ^ 2) u v).congr
  filter_upwards with x
  rw [score_density s h a y x]

/-- Literal heterodyne matrix elements, including the zero tilt. -/
theorem scoreEffect_inner {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (u v : Mode) : inner ℂ u (scoreEffect s h a y v) =
      ∫ x : ℂ, ((Real.exp (-s * opticalScore h a x y) / Real.pi : ℝ) : ℂ) *
        inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v := by
  rw [scoreEffect, tiltEffect_inner (score_valid hs hh a y)]
  apply integral_congr_ae
  filter_upwards with x
  rw [score_density s h a y x]

theorem scoreEffect_diagonal {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (v : Mode) : (inner ℂ v (scoreEffect s h a y v)).re =
      ∫ x : ℂ, Real.exp (-s * opticalScore h a x y) / Real.pi *
        ‖inner ℂ (oneModeCoherent x) v‖ ^ 2 := by
  rw [scoreEffect_inner hs hh]
  have he (x : ℂ) : ((Real.exp (-s * opticalScore h a x y) / Real.pi : ℝ) : ℂ) *
      inner ℂ v (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v =
      ((Real.exp (-s * opticalScore h a x y) / Real.pi *
        ‖inner ℂ (oneModeCoherent x) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, ← inner_conj_symm v (oneModeCoherent x), Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  simp_rw [he]
  rw [integral_complex_ofReal, Complex.ofReal_re]

def scoreFactor (m : ℕ) (s h a : ℝ) (y : ℂ) : Levels m →L[ℂ] Levels m :=
  inverseFactor m (1 + s * h) (scoreShift s a y)

theorem scoreFactor_exp (m : ℕ) (s h a : ℝ) (y : ℂ) :
    scoreFactor m s h a y = levelMatrix
      (NormedSpace.exp ((-((s : ℂ) * a * y)) • creationMatrix m) *
        Matrix.diagonal (fun j : Fin m => (Real.sqrt (1 + s * h) : ℂ) ^ (j.val + 1))) :=
  inverseFactor_exp m (1 + s * h) (scoreShift s a y)

/-- P_s(y) X = Π† and Π X = exp(s |y|²) D_y D_y†, on the full Fock space. -/
theorem score_inverse_compression (m : ℕ) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ)
    (y : ℂ) : ∃! X : Levels m →L[ℂ] Mode,
      (scoreEffect s h a y).comp X = adjoint (numberExtract m) ∧
      (numberExtract m).comp X =
        (Real.exp (s * ‖y‖ ^ 2) : ℂ) • (scoreFactor m s h a y).comp
          (adjoint (scoreFactor m s h a y)) :=
  displaced_inverse_compression m (score_valid hs hh a y) _

/-- Analytic output factor. Its phase is retained in the finite matrix. -/
def scoreW (s h a : ℝ) (x y : ℂ) : ℂ :=
  Complex.exp ((s : ℂ) * ((a : ℂ) * (conj x * y) - (h : ℂ) * (‖x‖ : ℂ) ^ 2 / 2))

theorem scoreW_weight (s h a : ℝ) (x y : ℂ) :
    ‖(Real.exp (-(s * ‖y‖ ^ 2) / 2) : ℂ) * scoreW s h a x y‖ ^ 2 =
      Real.exp (-s * opticalScore h a x y) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), scoreW,
    Complex.norm_exp, ← Real.exp_add, sq, ← Real.exp_add]
  congr 1
  unfold opticalScore
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_div]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

variable {m : ℕ}

def phasedMap (s h a : ℝ) (y : ℂ) (labels : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) :
    Levels m →L[ℂ] Levels m :=
  (levelMatrix (Matrix.diagonal (fun i => scoreW s h a (labels i) y))).comp L

theorem phasedMap_apply (s h a : ℝ) (y : ℂ) (labels : Fin m → ℂ)
    (L : Levels m →L[ℂ] Levels m) (x : Levels m) (i : Fin m) :
    phasedMap s h a y labels L x i = scoreW s h a (labels i) y * L x i := by
  simp [phasedMap, levelMatrix_apply, Matrix.diagonal_apply]

theorem phasedMap_norm_sq (s h a : ℝ) (y : ℂ) (labels : Fin m → ℂ)
    (L : Levels m →L[ℂ] Levels m) (x : Levels m) :
    ‖(Real.exp (-(s * ‖y‖ ^ 2) / 2) : ℂ) • phasedMap s h a y labels L x‖ ^ 2 =
      ∑ i, Real.exp (-s * opticalScore h a (labels i) y) * ‖L x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.smul_apply, phasedMap_apply, smul_eq_mul, ← mul_assoc, norm_mul, mul_pow, scoreW_weight]

/-- Sharp one-mode comparison at fixed y. For the protocol take L = √Z K.
There is no invertibility requirement on L, nor any constraint on the labels. -/
theorem single_mode_score_iff {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (labels : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c) :
    (∀ v : Mode, (∑ i, Real.exp (-s * opticalScore h a (labels i) y) *
      ‖L (numberExtract m v) i‖ ^ 2) ≤ c * ∫ x : ℂ,
        Real.exp (-s * opticalScore h a x y) / Real.pi * ‖inner ℂ (oneModeCoherent x) v‖ ^ 2) ↔
      ‖(phasedMap s h a y labels L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c := by
  have he := tilt_comparison_iff (score_valid hs hh a y) (s * ‖y‖ ^ 2)
    (phasedMap s h a y labels L) hc
  simp_rw [phasedMap_norm_sq] at he
  simp_rw [← scoreEffect_diagonal hs hh]
  exact he

end CVQKD.Discrete
