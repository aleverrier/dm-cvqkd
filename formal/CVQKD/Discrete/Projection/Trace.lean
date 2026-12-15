import CVQKD.Discrete.Projection.Cap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

variable (D : Instrument H J E)

/-- Any bound valid for the branch trace roots gives the distance of
the globally capped densities, even if the second field initially has
mass greater than one. -/
theorem Instrument.compare {u v : X → J → H}
    (hu : Integrable (fun z => D.emit (u z)) μ)
    (hu' : ∀ j, AEStronglyMeasurable (fun z => u z j) μ)
    (hv' : ∀ j, AEStronglyMeasurable (fun z => v z j) μ)
    {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ W : J → H →L[ℂ] H, (∀ a, ∑ j, ‖W j a‖^2 = ‖a‖^2) →
      (∫⁻ z, ∑ j, mass (W j (u z j - v z j)) ∂μ) ≤ ENNReal.ofReal δ) :
    let x := fun z => D.emit (u z)
    let y := fun z => D.emit (v z)
    Integrable y μ ∧ (∫ z, ‖capped μ x z - capped μ y z‖ ∂μ) ≤ 2 * Real.sqrt δ := by
  let d := fun z => D.emit (u z - v z)
  have hc := fun z => D.compatible (u z) (v z)
  have hm : AEStronglyMeasurable d μ :=
    D.emit_meas (v := fun z => u z - v z) (fun j => (hu' j).sub (hv' j))
  obtain ⟨W,hW,hw⟩ := D.roots
  have he (z : X) : ENNReal.ofReal (realTrace (d z)) =
      ∑ j, mass (W j (u z j - v z j)) := by
    rw [show realTrace (d z) = _ from hW (u z - v z),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rfl
  have hn : ∀ᵐ z ∂μ, 0 ≤ realTrace (d z) :=
    Eventually.of_forall (fun z => (hc z).gap.trace_nonneg)
  have hl : (∫⁻ z, ENNReal.ofReal (realTrace (d z)) ∂μ) ≤ ENNReal.ofReal δ := by
    simp_rw [he]
    exact h W hw
  have hi : Integrable (fun z => realTrace (d z)) μ :=
    ⟨traceCLM.continuous.comp_aestronglyMeasurable hm,
      (hasFiniteIntegral_iff_ofReal hn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  have hdi := integrable_of_positive_trace hm (Eventually.of_forall fun z => (hc z).gap) hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hl
  have hv := compatible_integrable hu hdi (D.emit_meas hv') hc
  exact ⟨hv,capped_distance hu hv hdi hc ((ENNReal.ofReal_le_ofReal_iff hd).mp hl)⟩

theorem capped_positive (μ : Measure X) {f : X → HermitianTC E} (hp : ∀ z, Positive (f z))
    (z : X) : Positive (capped μ f z) :=
  (hp z).smul (sq_nonneg _)

theorem capped_word [SeparableSpace E] {f : Sample n m → HermitianTC E}
    (hp : ∀ z, Positive (f z)) (y : Outcome n) :
    operator (wordMarginal (capped (sampleMeasure n m) f) y) ≤
      operator (wordMarginal f y) := by
  rw [word_formula _ (capped_positive _ hp),word_formula _ hp]
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  rw [map_sum,map_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [capped,map_smul]
  exact smul_le_of_le_one_left (by rw [nonneg_iff_isPositive]; exact hp _)
    (pow_le_one₀ (shrink_range _).1.le (shrink_range _).2)

end CVQKD.Discrete
