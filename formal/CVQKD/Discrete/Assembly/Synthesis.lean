import CVQKD.Discrete.Assembly.Coefficient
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

open MeasureTheory.Measure
variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (U : J → ModeUnitary n)

include hn h0 h1

omit [Fintype J] in
theorem assembled_sample (b : ParameterMatrix → ℂ) (hi : Integrable b (truncatedMeasure n η))
    (G : Set ParameterMatrix) (hg : MeasurableSet G) (r : Words n m) (y : Outcome n)
    (hy : y ∈ T.accepted r) (j : J) :
    assembled T L U (normalizedMeasure n η) (rescaled n η b) (G.indicator (originalWave n))
      (y,r) j = sampleVector L (U j) (physicalEveEquiv n (piece n η b G)) r y := by
  let B := (eveBra (abAction n (U j) (recordSample L r y)) :
    Joint n (CanonicalCopy n) →L[ℂ] CanonicalCopy n).comp
      (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
  have ha : ∀ᵐ X ∂truncatedMeasure n η, X ∈ matrixBall :=
    (ae_restrict_mem (measurableSet_truncatedDomain η)).mono
      (fun _ hx => truncatedDomain_subset_matrixBall h1 hx)
  have hc := integrable_expansion (n := n) (by omega) ha hi
  let f := fun X => B (normalizedCoherent n X)
  have hh : (∫ X in G, b X • f X ∂truncatedMeasure n η) = B (piece n η b G) := by
    rw [piece,← B.integral_comp_comm hc.integrableOn]
    simp only [map_smul,f]
  refine Eq.trans ?_ hh
  rw [← normalized_integral hn h0 h1 b f G hg,assembled]
  refine integral_congr_ae ?_
  filter_upwards [ae_parameter_posDef n h1] with Λ hΛ
  by_cases h : Λ ∈ G
  · simp only [testedRow,if_pos hy,Set.indicator_of_mem h,original_row hΛ]
    rfl
  · simp [testedRow,rotatedRow,h]

theorem assembled_output (D : Instrument (CanonicalCopy n) J E)
    (b : ParameterMatrix → ℂ) (hi : Integrable b (truncatedMeasure n η))
    (G : Set ParameterMatrix) (hg : MeasurableSet G) :
    (fun z => D.emit (assembled T L U (normalizedMeasure n η) (rescaled n η b)
      (G.indicator (originalWave n)) z)) =
      outputField T L D U (physicalEveEquiv n (piece n η b G)) := by
  funext z
  obtain ⟨y,r⟩ := z
  rw [output_eq]
  by_cases h : y ∈ T.accepted r
  · rw [Set.indicator_of_mem h]
    unfold Instrument.emit
    simp_rw [assembled_sample hn h0 h1 T L U b hi G hg r y h]
  · have hh : assembled T L U (normalizedMeasure n η) (rescaled n η b)
        (G.indicator (originalWave n)) (y,r) = fun _ => 0 := by
      funext j
      simp [assembled,testedRow,h]
    rw [hh,D.emit_zero,Set.indicator_of_notMem h]

end CVQKD.Discrete
