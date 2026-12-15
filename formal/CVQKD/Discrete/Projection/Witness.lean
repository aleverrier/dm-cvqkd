import CVQKD.Discrete.Projection.Criterion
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

open MeasureTheory.Measure CVQKD.Parallel.Reconciliation

variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)

def averagedField (μ : Measure X) (b : X → ℂ) (F : X → Wave n) :=
  fun z => D.emit (assembled T L U μ b F z)

variable {K : ℕ} (hn : 4 ≤ n) {η δ R : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (hR : 0 < R)
  {b : ParameterMatrix → ℂ} (hb : MemLp b 2 (normalizedMeasure n η))
  (hc : (∫ x, ‖b x‖^2 ∂normalizedMeasure n η) ≤ expansionBudget n K η)
  {G : Set ParameterMatrix} (hg : MeasurableSet G)

include hn h0 h1 hR hb hc hg

theorem protected_distance (hd : 0 ≤ δ) (hf : FilterTest n η R δ G)
    (hi : Integrable (averagedField T L D U (normalizedMeasure n η) b
      (G.indicator (originalWave n))) (sampleMeasure n m)) :
    let μ := normalizedMeasure n η
    let x := averagedField T L D U μ b (G.indicator (originalWave n))
    let y := averagedField T L D U μ b (G.indicator (filteredWave n R))
    Integrable y (sampleMeasure n m) ∧
      (∫ z, ‖capped (sampleMeasure n m) x z - capped (sampleMeasure n m) y z‖
        ∂sampleMeasure n m) ≤ 2 * Real.sqrt (comparisonLoss n K η δ L) := by
  let _ := normalizedMeasure_probability n hn h0 h1
  have ha := bounded_indicator L (bounded_original L hn h0 h1) hg
  have hz := bounded_indicator L (bounded_protected L hn h0 h1 hR) hg
  have ht : 0 ≤ expansionBudget n K η :=
    le_trans (integral_nonneg (fun _ => sq_nonneg _)) hc
  have he : 0 ≤ comparisonLoss n K η δ L := by
    unfold comparisonLoss frameConstant
    positivity
  refine D.compare hi (assembled_meas T L U hb.1 ha.1)
    (assembled_meas T L U hb.1 hz.1) he ?_
  intro W hw
  refine collected_error T L U hb ha hz hc W ?_
  have hD : ∀ᵐ Λ ∂normalizedMeasure n η, Λ ∈ truncatedDomain η :=
    Measure.ae_smul_measure (ae_restrict_mem (measurableSet_truncatedDomain η)) _
  filter_upwards [hD,ae_parameter_posDef n h1] with Λ hΛ hp
  exact tested_error L U G hp (by omega) hR W hw (fun hin => hf Λ hΛ hin _ hp hR)

theorem protected_cells [SeparableSpace E] (hn' : 4 ∣ n) (q : Quantization)
    (hi : Integrable (averagedField T L D U (normalizedMeasure n η) b
      (G.indicator (filteredWave n R))) (sampleMeasure n m)) :
    CellBound hn' q (capped (sampleMeasure n m) (averagedField T L D U
      (normalizedMeasure n η) b (G.indicator (filteredWave n R)))) (comparisonFactor n K η R L) := by
  let _ := normalizedMeasure_probability n hn h0 h1
  obtain ⟨hm,hp,ht,hs⟩ := reference_facts hn h0 h1 D
  refine gaussian_cells hn' q CVQKD.Integration.actual_covariance_measurable.2.1
    hs hm hp ht (capped_integrable hi)
    (Eventually.of_forall (capped_positive _ (fun _ => D.emit_positive _))) _ ?_
  filter_upwards [protected_mixture hn h0 h1 D T L U hg hb hc hR] with y hy
  exact (capped_word (fun _ => D.emit_positive _) y).trans hy

end CVQKD.Discrete
