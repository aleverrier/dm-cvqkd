import CVQKD.Discrete.Refined.Partition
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
variable {K j : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]

def Tests.radialLoss (K j : ℕ) (η u v δ : ℝ) :=
  2 * Real.sqrt (P.q K) + 2 * Real.sqrt (radialError n K j η u v δ (samplingMap C M))

theorem Tests.radial_witness (e : E) (he : ‖e‖ = 1) (hn : 4 ≤ n) (hn' : 4 ∣ n)
    (Q : Quantization) (hj : 0 < j) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n (K+j-1) η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hf : FilterTest n η R δ (P.removed u v)ᶜ) :
    ∃ f : Sample n m → HermitianTC E, Integrable f (sampleMeasure n m) ∧
      (∀ z, Positive (f z)) ∧ totalTrace (sampleMeasure n m) f ≤ 1 ∧
      CellBound hn' Q f (radialFactor n K j η R (samplingMap C M)) ∧
      (∫ z, ‖dataField P.score C M N z - f z‖ ∂sampleMeasure n m) ≤ P.radialLoss K j η u v δ := by
  let ρ := sourceInput C M N
  let τ := photonTruncate K ρ
  let hp := source_positive C M N
  have hτ : (TraceClass.trace (toTC τ)).re ≤ 1 :=
    (photonTruncate_trace_le K hp).trans (source_trace C M N).le
  obtain ⟨g,hg,_,hdist⟩ := radial_exclusion hn h0 h1 hj herr P.score P.bob
    P.bob_pass P.hs P.ht P.matrix P.bob_matrix _ P.score_disk P.bob_disk (toTC τ)
    (photonTruncate_positive K hp) (photonTruncate_supported K ρ) e he hτ u v
  let S := P.removed u v
  have hS : MeasurableSet S := (OpticalTilt.measurable_bad _ _ _ _).union
    (OpticalTilt.measurable_bad _ _ _ _)
  let x := canonicalInput n K (toTC τ)
  let y := copyPiece n η g Sᶜ
  let L := samplingMap C M
  let D := recoveryInstrument K hp e he
  let U := (fixedEnsemble n K).unitary
  have hm : totalTrace (sampleMeasure n m) (P.field N e he K (x-y)) ≤
      (j * (Real.exp (-u) + Real.exp (-v))) * ∫ Λ in S, radialEnergy g Λ ∂truncatedMeasure n η := by
    rw [totalTrace,(P.field_facts N e he K (x-y)).2]
    exact hdist
  have hy := (P.field_facts N e he K y).1
  obtain ⟨f,hi,hpos,ht,hc,hgap⟩ := radial_fields hn hn' Q h0 h1 P.score L D U hg
    hS.compl hR hd hf hy
  refine ⟨f,hi,hpos,ht,hc,?_⟩
  have hb := field_triangle (capped_integrable (P.field_facts N e he K x).1)
    (capped_integrable hy) hi (P.recovered_gap N e he K x y hm) hgap
  refine field_triangle (P.actual_integrable N)
    (capped_integrable (P.field_facts N e he K x).1) hi
    (P.physical_gap N e he K) (hb.trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hg.combine hn hj h0 h1 u v hd L hS) (by norm_num)

end CVQKD.Discrete
