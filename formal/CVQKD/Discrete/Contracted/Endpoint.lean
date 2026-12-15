import CVQKD.Discrete.Contracted.Witness
import CVQKD.Discrete.Contracted.Sample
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

def radialFactor (n K q : ℕ) (η R : ℝ) (L : Levels m →L[ℂ] Levels m) :=
  radialBudget n K q η * filterConstant n L R

theorem radial_fields [SeparableSpace E] (hn : 4 ≤ n) (hn' : 4 ∣ n) (Q : Quantization)
    (h0 : 0 < η) (h1 : η < 1) (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)
    (h : RadialExpansion n η g ψ) {G : Set ParameterMatrix} (hg : MeasurableSet G)
    {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ) (hf : FilterTest n η R δ G)
    (hx : Integrable (outputField T L D U (copyPiece n η g G)) (sampleMeasure n m)) :
    ∃ f : Sample n m → HermitianTC E, Integrable f (sampleMeasure n m) ∧
      (∀ z, Positive (f z)) ∧ totalTrace (sampleMeasure n m) f ≤ 1 ∧
      CellBound hn' Q f (radialFactor n K q η R L) ∧
      (∫ z, ‖capped (sampleMeasure n m) (outputField T L D U (copyPiece n η g G)) z -
        f z‖ ∂sampleMeasure n m) ≤ 2 * Real.sqrt (keptCost n η g G * (frameConstant n L * δ)) := by
  obtain ⟨hb,hc,hbudget⟩ := h.kept hn h0 h1 hg
  let B := radialOperator n g
  let b := keptAmplitude n η g G
  let μ := normalizedMeasure n η
  let y := averagedField T L D U μ b (G.indicator (contractWave B (filteredWave n R)))
  have heq : averagedField T L D U μ b (G.indicator (contractWave B (originalWave n))) =
      outputField T L D U (copyPiece n η g G) := radial_output hn h0 h1 T L U D h G hg
  have hw := radialOperator_bound (by omega : 0 < n) g
  have hh := contracted_distance T L D U hn h0 h1 hR B h.normalized_operator hw hb hc.le hg hd hf
    (heq.symm ▸ hx)
  dsimp only at hh
  have hy : Integrable y (sampleMeasure n m) := hh.1
  refine ⟨capped (sampleMeasure n m) y,capped_integrable hy,
    capped_positive _ (fun z => D.emit_positive _),capped_mass _ _,
    contracted_cells T L D U hn h0 h1 hR B h.normalized_operator hw hb
      (hc.le.trans hbudget) hg hn' Q hy,?_⟩
  rw [← heq]
  exact hh.2

end CVQKD.Discrete
