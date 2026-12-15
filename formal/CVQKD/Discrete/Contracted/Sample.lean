import CVQKD.Discrete.Contracted.Coefficients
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

variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}
  (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (U : J → ModeUnitary n)

include hn h0 h1

omit [Fintype J] in
theorem radial_sample (h : RadialExpansion n η g ψ)
    (G : Set ParameterMatrix) (hg : MeasurableSet G) (r : Words n m) (y : Outcome n)
    (hy : y ∈ T.accepted r) (j : J) :
    assembled T L U (normalizedMeasure n η) (keptAmplitude n η g G)
      (G.indicator (contractWave (radialOperator n g) (originalWave n)))
      (y,r) j = sampleVector L (U j) (copyPiece n η g G) r y := by
  let B := (eveBra (abAction n (U j) (recordSample L r y)) :
    Joint n (CanonicalCopy n) →L[ℂ] CanonicalCopy n)
  let f := fun X => B (radialVector n g X)
  have hc := h.integral (by omega) h1 G
  have hh : (∫ X in G, radialAmplitude g X • f X ∂truncatedMeasure n η) =
      B (copyPiece n η g G) := by
    rw [← hc.2,← B.integral_comp_comm hc.1.integrableOn]
    simp only [map_smul,f]
  refine Eq.trans ?_ hh
  rw [← normalized_integral hn h0 h1 (radialAmplitude g) f G hg,assembled]
  refine integral_congr_ae ?_
  filter_upwards [ae_parameter_posDef n h1] with Λ hΛ
  by_cases hx : Λ ∈ G
  · simp only [testedRow,if_pos hy,Set.indicator_of_mem hx,contractRow,original_row hΛ,
      keptAmplitude,rescaled,f,B,radialVector,eveBra_fiber]
    rfl
  · simp [testedRow,rotatedRow,hx]

theorem radial_output (D : Instrument (CanonicalCopy n) J E) (h : RadialExpansion n η g ψ)
    (G : Set ParameterMatrix) (hg : MeasurableSet G) :
    (fun z => D.emit (assembled T L U (normalizedMeasure n η) (keptAmplitude n η g G)
      (G.indicator (contractWave (radialOperator n g) (originalWave n))) z)) =
      outputField T L D U (copyPiece n η g G) := by
  funext z
  obtain ⟨y,r⟩ := z
  rw [output_eq]
  by_cases hy : y ∈ T.accepted r
  · rw [Set.indicator_of_mem hy]
    unfold Instrument.emit
    simp_rw [radial_sample hn h0 h1 T L U h G hg r y hy]
  · have hh : assembled T L U (normalizedMeasure n η) (keptAmplitude n η g G)
        (G.indicator (contractWave (radialOperator n g) (originalWave n))) (y,r) =
        fun _ => 0 := by
      funext j
      simp [assembled,testedRow,hy]
    rw [hh,D.emit_zero,Set.indicator_of_notMem hy]

end CVQKD.Discrete
