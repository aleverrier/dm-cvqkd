import CVQKD.Discrete.Assembly.Damage
import CVQKD.Discrete.Assembly.Synthesis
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

open CVQKD.Integration

variable [SeparableSpace E]

theorem word_formula (f : Sample n m → HermitianTC E) (hp : ∀ z, Positive (f z)) (y : Outcome n) :
    operator (wordMarginal f y) = (Real.pi⁻¹)^n • operator (∑ r, f (y,r)) := by
  have hi : Integrable (fun r => f (y,r)) (wordMeasure n m) := by
    rw [wordMeasure]
    exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
  rw [wordMarginal,densityIntegral_operator hi (Eventually.of_forall fun _ => hp _),
    ambientIntegral,wordMeasure,integral_smul_measure,integral_count,map_sum,
    ENNReal.toReal_ofReal (by positivity)]

variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (D : Instrument (CanonicalCopy n) J E)
include hn h0 h1

omit [SeparableSpace E] in
theorem reference_facts :
    AEStronglyMeasurable (comparisonState D) (normalizedMeasure n η) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, Positive (comparisonState D Λ)) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, realTrace (comparisonState D Λ) = 1) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ) := by
  have hm := eveMarginal_aestronglyMeasurable n hn h0 h1
  have hΛ := ae_parameter_posDef n h1 (η := η)
  refine ⟨?_,hΛ.mono (fun Λ h => D.reference_positive (eveMarginal_positive n (by omega) Λ h)),
    hΛ.mono (fun Λ h => (D.reference_trace _).trans (eveMarginal_trace n (by omega) Λ h)),
    hΛ.mono (fun Λ h => lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ h))⟩
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  exact ((diagonalBlock j).continuous.comp D.apply.continuous).comp_aestronglyMeasurable hm

theorem protected_mixture (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (U : J → ModeUnitary n) {G : Set ParameterMatrix} (hg : MeasurableSet G)
    {b : ParameterMatrix → ℂ} (hb : MemLp b 2 (normalizedMeasure n η)) {c : ℝ}
    (hc : (∫ Λ, ‖b Λ‖^2 ∂normalizedMeasure n η) ≤ c) {R : ℝ} (hR : 0 < R) :
    let μ := normalizedMeasure n η
    let f := fun z => D.emit (assembled T L U μ b (G.indicator (filteredWave n R)) z)
    ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤ (c * filterConstant n L R) •
      operator (gaussianEveReference n bobVariance (comparisonState D) μ y) := by
  let μ := normalizedMeasure n η
  let _ : IsProbabilityMeasure μ := normalizedMeasure_probability n hn h0 h1
  obtain ⟨hm,hp,ht,hs⟩ := reference_facts hn h0 h1 D
  have hj := gaussianEveJoint_integrable n actual_covariance_measurable.2.1 hs hm hp ht
  let F := G.indicator (filteredWave n R)
  have hw := bounded_indicator L (bounded_protected L hn h0 h1 hR) hg
  have ha : ∀ᵐ y ∂volume, ∀ (r : Words n m) (j : J),
      MemLp (testedRow T L (U j) F r y) 2 μ :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun j => tested_square T L hw (U j) r
  dsimp only
  filter_upwards [hj.prod_left_ae,ha] with y hi hv
  let g := fun Λ => gaussianDensity n (bobVariance Λ) y • comparisonState D Λ
  have hq : ∀ᵐ Λ ∂μ, Positive (g Λ) := by
    filter_upwards [hp,hs] with Λ hΛ h
    exact hΛ.smul (gaussianDensity_nonneg n h y)
  have h0' := prefactor_nonnegative (n := n) L hR
  let w := fun r j => testedRow T L (U j) F r y
  have hu := D.mean_order w hb hv hc (hi.smul (prefactor n L R))
    (hq.mono (fun _ h => h.smul h0'))
    ((ae_parameter_posDef n h1).mono fun _ h => pointwise_protected T L D U G y h (by omega) hR)
  change operator (∑ r, D.emit (coherentArray μ b (w r))) ≤ c • operator
    (densityIntegral (fun Λ => prefactor n L R • g Λ) μ) at hu
  rw [densityIntegral_smul hi hq h0',map_smul] at hu
  rw [word_formula _ (fun z => D.emit_positive _)]
  refine le_trans (smul_le_smul_of_nonneg_left hu (by positivity : 0 ≤ (Real.pi⁻¹)^n)) ?_
  rw [smul_smul,smul_smul]
  have he : ((Real.pi⁻¹)^n * c) * prefactor n L R = c * filterConstant n L R := by
    unfold prefactor
    rw [inv_pow]
    field_simp
  rw [he]
  exact le_rfl

end CVQKD.Discrete
