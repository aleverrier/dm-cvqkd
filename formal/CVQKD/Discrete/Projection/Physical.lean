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

open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)
  [SeparableSpace E]

def Tests.initial (K : ℕ) := P.field N e he K
  (canonicalInput n K (toTC (photonTruncate K (sourceInput C M N))))

/-- Real accepted output compared through the cutoff density. The real
experiment is unchanged, and the recovered vector need not have unit mass. -/
theorem Tests.physical_gap (K : ℕ) :
    (∫ z, ‖dataField P.score C M N z -
      capped (sampleMeasure n m) (P.initial N e he K) z‖ ∂sampleMeasure n m) ≤
        2 * Real.sqrt (P.q K) := by
  let ρ := sourceInput C M N
  let x := dataField P.score C M N
  let R : Joint n E →L[ℂ] Joint n E := evePhotonCutoff K
  let Φ := readDensity P.score (samplingMap C M) (E := E)
  let d := fun z => Φ z (sandwichMap (1-R) ρ)
  let y := fun z => Φ z (photonTruncate K ρ)
  let μ := sampleMeasure n m
  have hx : Integrable x μ := P.actual_integrable N
  have hy : Integrable y μ := integrable_read _ _ P.hs P.matrix P.score_disk _
  have hd : Integrable d μ := integrable_read _ _ P.hs P.matrix P.score_disk _
  have ht : totalTrace μ d ≤ P.q K := by
    unfold totalTrace d Φ
    simp_rw [P.energy_eq]
    exact mixed_tail _ _ P.hr P.energy_one P.energy_zero P.energy_disk K
      (source_positive C M N) (source_trace C M N).le
  have hi : sandwichMap (1 : Joint n E →L[ℂ] Joint n E) ρ = ρ := by
    apply operator_injective
    simp [sandwichMap_operator,sandwich]
    rfl
  have hc : ∀ z, Compatible (x z) (y z) (d z) := by
    intro z
    have hh := compatible_sandwich (source_positive C M N) 1 R
    rw [hi] at hh
    exact hh.map (Φ z) (fun _ h => read_positive _ _ z h)
  have heq : P.initial N e he K = y := output_canonical _ _ K (source_positive C M N) e he
  rw [heq]
  have h := capped_distance hx hy hd hc ht
  have hm : totalTrace μ x ≤ 1 := dataField_mass P.score C M N hx
  rw [capped_eq hm] at h
  exact h

omit [SeparableSpace E] in
theorem Tests.recovered_gap (K : ℕ) (u v : Joint n (CanonicalCopy n))
    {δ : ℝ} (hd : totalTrace (sampleMeasure n m) (P.field N e he K (u-v)) ≤ δ) :
    (∫ z, ‖capped (sampleMeasure n m) (P.field N e he K u) z -
      capped (sampleMeasure n m) (P.field N e he K v) z‖ ∂sampleMeasure n m) ≤
      2 * Real.sqrt δ := by
  refine capped_distance (P.field_facts N e he K u).1 (P.field_facts N e he K v).1
    (P.field_facts N e he K (u-v)).1 ?_ hd
  intro z
  let D := recoveryInstrument K (source_positive C M N) e he
  exact (compatible_vectors u v).map
    (postMap P.score (samplingMap C M) D (fixedEnsemble n K).unitary z)
    (postMap_positive _ _ D _ z)

end CVQKD.Discrete
