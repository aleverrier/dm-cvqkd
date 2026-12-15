import CVQKD.Discrete.Protocol.Density

/-! A zero Alice coefficient allows a Bob-only energy test. Its weight factors
out of the existing unweighted frame estimate at each fixed Bob record. -/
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


theorem closed_tensor_score {s h : ℝ} (hs : 0 ≤ s) (a : ℝ) (ha : a ^ 2 ≤ h)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Outcome n)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i)
    (ψ : EveSpace (Occupation (ABModes n)) H) (R : H →L[ℂ] H) (U : ModeUnitary n) :
    ∑ r, samplePrice s h a q (WithLp.ofLp y) r *
      mass (R (eveBra (abAction n U (recordSample L r y)) ψ)) ≤
      (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x : Outcome n, fieldPrice s h a (WithLp.ofLp y)
        (WithLp.ofLp x) * mass (R (recordVector ψ (recordAction n U (x,y)))) := by
  by_cases hh : 0 < h
  · exact rotated_tensor_score hs hh a q L y c hc hL ψ R U
  have hh0 : h = 0 := by nlinarith
  have ha0 : a = 0 := by nlinarith
  subst h a
  have hL0 : ∀ i, ‖(phasedMap 0 1 0 (y i) q L).comp (scoreFactor m 0 1 0 (y i))‖ ^ 2 ≤ c i := by
    simpa [phasedMap,scoreW,scoreFactor,scoreShift] using hL
  have he := rotated_tensor_score (le_refl 0) zero_lt_one 0 q L y c hc hL0 ψ R U
  let d := ∏ i, ENNReal.ofReal (Real.exp (-s * ‖y i‖ ^ 2))
  have hsamp (r : Fin n → Fin m) : samplePrice s 0 0 q (WithLp.ofLp y) r =
      d * samplePrice 0 1 0 q (WithLp.ofLp y) r := by
    simp [samplePrice,scoreWeight,opticalScore,d]
  have hw (x : Fin n → ℂ) : fieldPrice s 0 0 (WithLp.ofLp y) x =
      d * fieldPrice 0 1 0 (WithLp.ofLp y) x := by
    unfold fieldPrice d
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [scoreWeight,opticalScore,mul_comm]
  have hd : d ≠ ⊤ := ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  simp_rw [hsamp, hw, mul_assoc d]
  rw [← Finset.mul_sum, lintegral_const_mul' _ _ hd, mul_left_comm _ d]
  exact mul_le_mul_right he d


theorem closed_branchDensity_le (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) (y : Outcome n) :
    branchDensity T L U ψ R y ≤ ENNReal.ofReal (Real.exp (T.exponent s)) *
      ∫⁻ x : Outcome n, upperDensity s T.h T.a ψ R (recordAction n U (x,y)) := by
  by_cases hy : T.profile y
  · have hrow := closed_tensor_score hs T.a ha T.q L y (fun i => Real.exp (T.price (y i)))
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

theorem closed_integrated_branch (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) :
    (∫⁻ y, branchDensity T L U ψ R y) ≤ ENNReal.ofReal (Real.exp (T.exponent s)) *
      ∫⁻ z, upperDensity s T.h T.a ψ R z ∂volume.prod volume := by
  refine (lintegral_mono (closed_branchDensity_le T hs ha L hL U ψ R)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    rotate_integral U (measurable_upperDensity _ _ _ ψ R)]

theorem closed_sum_branches_le (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : J → ModeUnitary n) (ψ : Joint n H) (R : J → H →L[ℂ] H)
    (hR : ∀ z, ∑ j, ‖R j z‖ ^ 2 = ‖z‖ ^ 2) :
    (∫⁻ y, ∑ j, branchDensity T L (U j) ψ (R j) y) ≤
      ENNReal.ofReal (Real.exp (T.exponent s)) * ∫⁻ z,
        upperDensity s T.h T.a ψ (ContinuousLinearMap.id ℂ H) z ∂volume.prod volume := by
  rw [lintegral_finsetSum _ (f := fun j => branchDensity T L (U j) ψ (R j))
    (fun j _ => measurable_branchDensity T L (U j) ψ (R j))]
  refine (Finset.sum_le_sum (fun j _ => closed_integrated_branch T hs ha L hL (U j) ψ (R j))).trans_eq ?_
  rw [← Finset.mul_sum, ← lintegral_finsetSum _
    (f := fun j => upperDensity s T.h T.a ψ (R j))
    (fun j _ => measurable_upperDensity _ _ _ ψ (R j))]
  simp_rw [sum_upperDensity ψ R hR]

theorem closed_integrated_two_mode (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ X, X.val.IsPositive → (Φ X).val.IsPositive)
    (ht : ∀ X, trace (Φ X) = trace X)
    (U : J → ModeUnitary n) (ψ : Joint n H) :
    Integrable (retainedDensity T L Φ U ψ) ∧
      retainedMass T L Φ U ψ ≤ Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ := by
  obtain ⟨R, hR, hsum⟩ := branch_roots Φ hp ht
  obtain ⟨hm, hn, he⟩ := retained_facts T L Φ U ψ R hR
  have hb := closed_sum_branches_le T hs ha L hL U ψ R hsum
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
