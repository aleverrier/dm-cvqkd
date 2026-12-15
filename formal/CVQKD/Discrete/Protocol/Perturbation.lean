import CVQKD.Discrete.Protocol.FlagMass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels
  CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000


theorem negative_projector (x : H) : rankOneHermitian (-x) = rankOneHermitian x := by
  apply operator_injective
  ext z
  simp [InnerProductSpace.rankOne_apply]

/-- A trace-norm perturbation bound for a positive operator-valued readout.
No pointwise density is divided by its mass. -/
theorem readout_distance {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Φ : X → HermitianTC H →ₗ[ℝ] HermitianTC E) (hp : ∀ z ρ, Positive ρ → Positive (Φ z ρ))
    (e : H) (he : ‖e‖ = 1) (x y : H)
    (hi : ∀ v, Integrable (fun z => Φ z (rankOneHermitian v)) μ)
    {a b : ℝ} (hx : (∫ z, realTrace (Φ z (rankOneHermitian x)) ∂μ) ≤ a)
    (hd : (∫ z, realTrace (Φ z (rankOneHermitian (x-y))) ∂μ) ≤ b) :
    (∫ z, ‖Φ z (rankOneHermitian x) - Φ z (rankOneHermitian y)‖ ∂μ) ≤
      b + 2 * Real.sqrt (a*b) := by
  let R := rankOneHermitian e
  let A := rankOne ℂ (-x) e
  let B := rankOne ℂ (x-y) e
  have act (v : H) : rankOne ℂ v e e = v := by
    rw [rankOne_apply, inner_self_eq_norm_sq_to_K, he]
    simp
  have hA : sandwichMap A R = rankOneHermitian x := by
    rw [show R = rankOneHermitian e from rfl, sandwichMap_rankOneHermitian,
      show A e = -x from act _, negative_projector]
  have hB : sandwichMap B R = rankOneHermitian (x-y) := by
    rw [show R = rankOneHermitian e from rfl, sandwichMap_rankOneHermitian,show B e = _ from act (x-y)]
  have heq : symmetricCross R A B =
      rankOneHermitian y - rankOneHermitian x - rankOneHermitian (x-y) := by
    rw [symmetricCross_eq_sandwich_sub,hA,hB,show R = rankOneHermitian e from rfl,
      sandwichMap_rankOneHermitian,add_apply, show A e = -x from act _,
      show B e = _ from act (x-y),show -x + (x-y) = -y by abel,negative_projector]
  have htr (v : H) : Integrable (fun z => realTrace (Φ z (rankOneHermitian v))) μ :=
    traceCLM.integrable_comp (hi v)
  have hc : Integrable (fun z => ‖Φ z (symmetricCross R A B)‖) μ := by
    simp_rw [heq,map_sub]
    exact (((hi y).sub (hi x)).sub (hi (x-y))).norm
  have hcross := integral_symmetricCross_norm_le μ Φ hp (rankOneHermitian_positive e) A B
    (by change Integrable (fun z => realTrace (Φ z (sandwichMap A R))) μ; rw [hA]; exact htr x)
    (by change Integrable (fun z => realTrace (Φ z (sandwichMap B R))) μ; rw [hB]; exact htr (x-y)) hc
  change (∫ z, ‖Φ z (symmetricCross R A B)‖ ∂μ) ≤
    2 * Real.sqrt ((∫ z, realTrace (Φ z (sandwichMap A R)) ∂μ) *
      (∫ z, realTrace (Φ z (sandwichMap B R)) ∂μ)) at hcross
  rw [hA,hB] at hcross
  have hn (v : H) : 0 ≤ ∫ z, realTrace (Φ z (rankOneHermitian v)) ∂μ :=
    integral_nonneg (fun z => (hp z _ (rankOneHermitian_positive v)).trace_nonneg)
  refine le_trans ?_ (add_le_add hd (hcross.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul hx hd (hn _) ((hn _).trans hx))) (by norm_num))))
  rw [← integral_add (htr _) hc]
  apply integral_mono ((hi x).sub (hi y)).norm ((htr _).add hc)
  intro z
  change ‖Φ z (rankOneHermitian x) - Φ z (rankOneHermitian y)‖ ≤
    realTrace (Φ z (rankOneHermitian (x-y))) + ‖Φ z (symmetricCross R A B)‖
  rw [norm_sub_rev, ← (hp z _ (rankOneHermitian_positive (x-y))).traceNorm_eq,
    add_comm, heq, map_sub, map_sub]
  exact (le_of_eq (congrArg norm (sub_add_cancel _ _).symm)).trans (norm_add_le _ _)


theorem trace_budget {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : X → HermitianTC E) (hf : Integrable f μ) (hg : Integrable g μ)
    (ht : (∫ z, realTrace (f z) ∂μ) ≤ 1) {d : ℝ} (hd : (∫ z, ‖f z - g z‖ ∂μ) ≤ d) :
    (∫ z, realTrace (g z) ∂μ) ≤ 1 + d := by
  refine le_trans ?_ (add_le_add ht hd)
  have hi : Integrable (fun z => realTrace (f z)) μ := traceCLM.integrable_comp hf
  have hn : Integrable (fun z => ‖f z - g z‖) μ := (hf.sub hg).norm
  rw [← integral_add hi hn]
  apply integral_mono (traceCLM.integrable_comp hg) (hi.add hn)
  intro z
  change realTrace (g z) ≤ realTrace (f z) + ‖f z - g z‖
  have he : |realTrace (f z - g z)| ≤ ‖f z - g z‖ := abs_trace_le_traceNorm _
  rw [map_sub] at he
  linarith [(abs_le.mp he).1]

theorem field_triangle {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    {d t : ℝ} (hd : (∫ z, ‖f z - g z‖ ∂μ) ≤ d) (ht : (∫ z, ‖g z - h z‖ ∂μ) ≤ t) :
    (∫ z, ‖f z - h z‖ ∂μ) ≤ d+t := by
  have hfg : Integrable (fun z => ‖f z - g z‖) μ := (hf.sub hg).norm
  have hgh : Integrable (fun z => ‖g z - h z‖) μ := (hg.sub hh).norm
  refine le_trans ?_ (add_le_add hd ht)
  rw [← integral_add hfg hgh]
  exact integral_mono ((hf.sub hh).norm) (hfg.add hgh) (fun z => norm_sub_le_norm_sub_add_norm_sub
    (f z) (g z) (h z))

end CVQKD.Discrete
