import CVQKD.Discrete.Contracted.Pointwise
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
variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (D : Instrument (CanonicalCopy n) J E)
  (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
  (hmB : AEStronglyMeasurable B (normalizedMeasure n η)) (hB : ∀ Λ, ‖B Λ‖ ≤ 1)
include hn h0 h1 hmB hB

omit [SeparableSpace E] in
theorem contracted_facts :
    AEStronglyMeasurable (contractedState D B) (normalizedMeasure n η) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, Positive (contractedState D B Λ)) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, realTrace (contractedState D B Λ) = 1) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ) := by
  have hm := eveMarginal_aestronglyMeasurable n hn h0 h1
  have hΛ := ae_parameter_posDef n h1 (η := η)
  have he := fun Λ h => completeReference_facts (B Λ) (hB Λ) _
    (eveMarginal_positive n (by omega) Λ h) (eveMarginal_trace n (by omega) Λ h)
  refine ⟨?_,hΛ.mono (fun Λ h => D.reference_positive (he Λ h).1),
    hΛ.mono (fun Λ h => (D.reference_trace _).trans (he Λ h).2.1),
    hΛ.mono (fun Λ h => lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ h))⟩
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  exact ((diagonalBlock j).continuous.comp D.apply.continuous).comp_aestronglyMeasurable
    (completeReference_meas hmB hm)

theorem contracted_mixture (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (U : J → ModeUnitary n) {G : Set ParameterMatrix} (hg : MeasurableSet G)
    {b : ParameterMatrix → ℂ} (hb : MemLp b 2 (normalizedMeasure n η)) {c : ℝ}
    (hc : (∫ Λ, ‖b Λ‖^2 ∂normalizedMeasure n η) ≤ c) {R : ℝ} (hR : 0 < R) :
    let μ := normalizedMeasure n η
    let f := fun z => D.emit (assembled T L U μ b (G.indicator (contractWave B (filteredWave n R))) z)
    ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤ (c * filterConstant n L R) •
      operator (gaussianEveReference n bobVariance (contractedState D B) μ y) := by
  let μ := normalizedMeasure n η
  let _ : IsProbabilityMeasure μ := normalizedMeasure_probability n hn h0 h1
  obtain ⟨hm,hp,ht,hs⟩ := contracted_facts hn h0 h1 D B hmB hB
  have hj := gaussianEveJoint_integrable n actual_covariance_measurable.2.1 hs hm hp ht
  let F := G.indicator (contractWave B (filteredWave n R))
  have hw := bounded_indicator L (bounded_contracted L hmB hB
    (bounded_protected L hn h0 h1 hR)) hg
  have ha : ∀ᵐ y ∂volume, ∀ (r : Words n m) (j : J),
      MemLp (testedRow T L (U j) F r y) 2 μ :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun j => tested_square T L hw (U j) r
  dsimp only
  filter_upwards [hj.prod_left_ae,ha] with y hi hv
  let g := fun Λ => gaussianDensity n (bobVariance Λ) y • contractedState D B Λ
  have hq : ∀ᵐ Λ ∂μ, Positive (g Λ) := by
    filter_upwards [hp,hs] with Λ hΛ h
    exact hΛ.smul (gaussianDensity_nonneg n h y)
  have h0' := prefactor_nonnegative (n := n) L hR
  let w := fun r j => testedRow T L (U j) F r y
  have hu := D.mean_order w hb hv hc (hi.smul (prefactor n L R))
    (hq.mono (fun _ h => h.smul h0'))
    ((ae_parameter_posDef n h1).mono fun _ h => pointwise_contracted T L D U B G y h (by omega) (hB _) hR)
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
