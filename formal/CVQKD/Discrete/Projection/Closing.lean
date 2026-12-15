import CVQKD.Discrete.Projection.Reduction
import CVQKD.Discrete.Projection.Witness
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

open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)
  [SeparableSpace E]

theorem sampling_ne_zero (C : Constellation m) (M : Mixing m) : samplingMap C M ≠ 0 := by
  intro h
  have he (i : Fin m) : physicalRow C i = 0 := by
    rw [← exact_preparation C M i,h]
    simp [combine,entry]
  have ht := C.total
  simp_rw [← physicalRow_norm C, he] at ht
  simp at ht

def Tests.loss (K : ℕ) (η u v δ : ℝ) :=
  P.opticalBudget K η u v + 2 * Real.sqrt (comparisonLoss n K η δ (samplingMap C M))

include e he in
theorem Tests.cell_witness (hn : 4 ≤ n) (hn' : 4 ∣ n) (q : Quantization)
    {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (herr : errorBound n K η < 1)
    (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hf : FilterTest n η R δ (P.removed u v)ᶜ) :
    ∃ f : Sample n m → HermitianTC E, Integrable f (sampleMeasure n m) ∧
      (∀ z, Positive (f z)) ∧ totalTrace (sampleMeasure n m) f ≤ 1 ∧
      CellBound hn' q f (comparisonFactor n K η R (samplingMap C M)) ∧
      (∫ z, ‖dataField P.score C M N z - f z‖ ∂sampleMeasure n m) ≤ P.loss K η u v δ := by
  obtain ⟨b,⟨hi,h2,hb,_⟩,hdist⟩ := P.capped_reduction N e he hn h0 h1 herr u v
  obtain ⟨hs,hc⟩ := coefficient_cost hn h0 h1 b hi h2 hb
  let L := samplingMap C M
  let D := recoveryInstrument K (source_positive C M N) e he
  let U := (fixedEnsemble n K).unitary
  let G := (P.removed u v)ᶜ
  let μ := normalizedMeasure n η
  let x := P.keptField N e he K η u v b
  let y := averagedField P.score L D U μ (rescaled n η b) (G.indicator (filteredWave n R))
  have heq : averagedField P.score L D U μ (rescaled n η b)
      (G.indicator (originalWave n)) = x :=
    assembled_output hn h0 h1 P.score L U D b hi G (P.survivors u v)
  have hx : Integrable x (sampleMeasure n m) :=
    (P.field_facts N e he K (physicalEveEquiv n (piece n η b G))).1
  have hh := protected_distance P.score L D U hn h0 h1 hR hs hc (P.survivors u v) hd hf
    (heq.symm ▸ hx)
  dsimp only at hh
  rw [heq] at hh
  have hy : Integrable y (sampleMeasure n m) := hh.1
  refine ⟨capped (sampleMeasure n m) y,capped_integrable hy,
    capped_positive _ (fun z => D.emit_positive _),capped_mass _ _,
    protected_cells P.score L D U hn h0 h1 hR hs hc (P.survivors u v) hn' q hy,?_⟩
  exact field_triangle (P.actual_integrable N) (capped_integrable hx) (capped_integrable hy)
    hdist hh.2

end CVQKD.Discrete
