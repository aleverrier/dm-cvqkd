import CVQKD.Discrete.Recovery.Field
import CVQKD.Discrete.Recovery.Profile

/-! The retained probabilities are computed by the diagonal blocks of the
instrument. After the disk charge and rotation, all flags are evaluated on
the same unprojected continuous vector. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- A flag controls the optical bra on its own output block. -/
def sampleVector (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (ψ : Joint n H) (r : Fin n → Fin m) (y : Outcome n) : H :=
  eveBra (abAction n U (recordSample L r y)) ψ

theorem continuous_sampleVector (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (ψ : Joint n H) (r : Fin n → Fin m) : Continuous (sampleVector L U ψ r) :=
  (continuous_eveBra.comp ((abAction n U).continuous.comp
    (continuous_recordSample L r))).clm_apply continuous_const

def retainedDensity (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (U : J → ModeUnitary n) (ψ : Joint n H)
    (y : Outcome n) : ℝ :=
  ∑ j, ∑ r, (T.accepted r).indicator
    (fun z => (trace (branchState Φ j (sampleVector L (U j) ψ r z))).re) y

def retainedMass (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (U : J → ModeUnitary n) (ψ : Joint n H) : ℝ :=
  (Real.pi⁻¹) ^ n * ∫ y, retainedDensity T L Φ U ψ y

def branchDensity (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) (y : Outcome n) : ℝ≥0∞ :=
  ∑ r, (T.accepted r).indicator (fun z => mass (R (sampleVector L U ψ r z))) y

theorem measurable_branchDensity (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) :
    Measurable (branchDensity T L U ψ R) :=
  Finset.measurable_fun_sum _ fun r _ =>
    (((R.continuous.comp (continuous_sampleVector L U ψ r)).norm.pow 2).measurable.ennreal_ofReal
      ).indicator (T.measurable_accepted r)

theorem branchDensity_le (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (hh : 0 < T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) (y : Outcome n) :
    branchDensity T L U ψ R y ≤ ENNReal.ofReal (Real.exp (T.exponent s)) *
      ∫⁻ x : Outcome n, upperDensity s T.h T.a ψ R (recordAction n U (x,y)) := by
  by_cases hy : T.profile y
  · have hrow := rotated_tensor_score hs hh T.a T.q L y (fun i => Real.exp (T.price (y i)))
      (fun _ => (Real.exp_pos _).le) (fun i => hL (y i) (hy.1 i)) ψ R U
    refine (T.charge_accepted hs y (fun r z => mass (R (sampleVector L U ψ r z)))).trans ?_
    rw [ScoreTest.exponent, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    apply mul_le_mul_right
    refine hrow.trans (mul_le_mul' (T.profile_cost y hy) (le_of_eq ?_))
    apply lintegral_congr
    intro x
    unfold upperDensity
    change _ = fieldPrice s T.h T.a (WithLp.ofLp (outcomeAction n U y))
      (WithLp.ofLp (outcomeAction n U x)) * _
    rw [fieldPrice_invariant]
  · have hzero (r : Fin n → Fin m) : y ∉ T.accepted r := fun h => hy h.1
    simp only [branchDensity, Set.indicator_of_notMem (hzero _), Finset.sum_const_zero]
    exact bot_le

theorem integrated_branch (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (hh : 0 < T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) :
    (∫⁻ y, branchDensity T L U ψ R y) ≤ ENNReal.ofReal (Real.exp (T.exponent s)) *
      ∫⁻ z, upperDensity s T.h T.a ψ R z ∂volume.prod volume := by
  refine (lintegral_mono (branchDensity_le T hs hh L hL U ψ R)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    rotate_integral U (measurable_upperDensity _ _ _ ψ R)]

theorem sum_upperDensity {s h a : ℝ} (ψ : Joint n H)
    (R : J → H →L[ℂ] H) (hR : ∀ z, ∑ j, ‖R j z‖ ^ 2 = ‖z‖ ^ 2)
    (z : Outcome n × Outcome n) :
    ∑ j, upperDensity s h a ψ (R j) z =
      upperDensity s h a ψ (ContinuousLinearMap.id ℂ H) z := by
  unfold upperDensity mass
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), hR]
  rfl

theorem sum_branches_le (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (hh : 0 < T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : J → ModeUnitary n) (ψ : Joint n H) (R : J → H →L[ℂ] H)
    (hR : ∀ z, ∑ j, ‖R j z‖ ^ 2 = ‖z‖ ^ 2) :
    (∫⁻ y, ∑ j, branchDensity T L (U j) ψ (R j) y) ≤
      ENNReal.ofReal (Real.exp (T.exponent s)) * ∫⁻ z,
        upperDensity s T.h T.a ψ (ContinuousLinearMap.id ℂ H) z ∂volume.prod volume := by
  rw [lintegral_finsetSum _ (f := fun j => branchDensity T L (U j) ψ (R j))
    (fun j _ => measurable_branchDensity T L (U j) ψ (R j))]
  refine (Finset.sum_le_sum (fun j _ => integrated_branch T hs hh L hL (U j) ψ (R j))).trans_eq ?_
  rw [← Finset.mul_sum, ← lintegral_finsetSum _
    (f := fun j => upperDensity s T.h T.a ψ (R j))
    (fun j _ => measurable_upperDensity _ _ _ ψ (R j))]
  simp_rw [sum_upperDensity ψ R hR]

theorem retained_facts (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (U : J → ModeUnitary n) (ψ : Joint n H)
    (R : J → H →L[ℂ] H) (hR : ∀ j z, ‖R j z‖ ^ 2 = (trace (branchState Φ j z)).re) :
    Measurable (retainedDensity T L Φ U ψ) ∧ (∀ y, 0 ≤ retainedDensity T L Φ U ψ y) ∧
      ∀ y, ENNReal.ofReal (retainedDensity T L Φ U ψ y) =
        ∑ j, branchDensity T L (U j) ψ (R j) y := by
  let f (j : J) (r : Fin n → Fin m) :=
    (T.accepted r).indicator (fun z => ‖R j (sampleVector L (U j) ψ r z)‖ ^ 2)
  have he (y : Outcome n) : retainedDensity T L Φ U ψ y = ∑ j, ∑ r, f j r y := by
    simp only [retainedDensity, ← hR, f]
  have hp (j : J) (r : Fin n → Fin m) (y : Outcome n) : 0 ≤ f j r y :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) y
  have hn (j : J) (y : Outcome n) : 0 ≤ ∑ r, f j r y :=
    Finset.sum_nonneg fun r _ => hp j r y
  refine ⟨?_, fun y => (Finset.sum_nonneg fun j _ => hn j y).trans_eq (he y).symm, ?_⟩
  · rw [show retainedDensity T L Φ U ψ = _ from funext he]
    exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun r _ =>
      (((R j).continuous.comp (continuous_sampleVector L (U j) ψ r)).norm.pow 2).measurable.indicator
        (T.measurable_accepted r)
  · intro y
    rw [he, ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j y)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => hp j r y)]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : y ∈ T.accepted r <;> simp [h, f, mass]

/-- The integrated comparison with an arbitrary finite positive
trace-preserving flagged map. Integrability is part of the conclusion. -/
theorem integrated_two_mode (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (hh : 0 < T.h)
    (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ X, X.val.IsPositive → (Φ X).val.IsPositive)
    (ht : ∀ X, trace (Φ X) = trace X)
    (U : J → ModeUnitary n) (ψ : Joint n H) :
    Integrable (retainedDensity T L Φ U ψ) ∧
      retainedMass T L Φ U ψ ≤ Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ := by
  obtain ⟨R, hR, hsum⟩ := branch_roots Φ hp ht
  obtain ⟨hm, hn, he⟩ := retained_facts T L Φ U ψ R hR
  have hb := sum_branches_le T hs hh L hL U ψ R hsum
  simp_rw [← he, upperDensity_integral hs ha, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hb
  have hnn : 0 ≤ᵐ[volume] retainedDensity T L Φ U ψ := Filter.Eventually.of_forall hn
  have hi : Integrable (retainedDensity T L Φ U ψ) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hb
  have hpos : 0 ≤ ∫ z, tiltedMass s T.h T.a ψ z ∂volume.prod volume :=
    integral_nonneg (fun _ => by unfold tiltedMass; positivity)
  have hc := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  unfold retainedMass twoModeForm
  refine (mul_le_mul_of_nonneg_left hc (show 0 ≤ Real.pi⁻¹ ^ n by positivity)).trans_eq ?_
  rw [two_mul, pow_add]
  ring

end CVQKD.Discrete
