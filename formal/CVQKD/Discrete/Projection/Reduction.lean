import CVQKD.Discrete.Projection.Physical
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

def exclusionBudget (n K : ℕ) (η u v : ℝ) :=
  (Real.exp (-u) + Real.exp (-v)) * (1 / (1 - errorBound n K η))

def Tests.opticalBudget (K : ℕ) (η u v : ℝ) :=
  2 * Real.sqrt (P.q K) + 2 * Real.sqrt (exclusionBudget n K η u v)

theorem Tests.survivors (u v : ℝ) : MeasurableSet (P.removed u v)ᶜ := by
  apply MeasurableSet.compl
  exact (OpticalTilt.measurable_bad _ _ _ _).union (OpticalTilt.measurable_bad _ _ _ _)

theorem Tests.capped_reduction (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ) :
    ∃ b, Tests.isExpansion N C M K η b ∧
      (∫ z, ‖dataField P.score C M N z -
        capped (sampleMeasure n m) (P.keptField N e he K η u v b) z‖
          ∂sampleMeasure n m) ≤ P.opticalBudget K η u v := by
  let ρ := sourceInput C M N
  let τ := photonTruncate K ρ
  let hp := source_positive C M N
  have hτ : (TraceClass.trace (toTC τ)).re ≤ 1 :=
    (photonTruncate_trace_le K hp).trans (source_trace C M N).le
  obtain ⟨b,hi,h2,hb,hx,hd⟩ := canonical_exclusion hn h0 h1 herr P.score P.bob
    P.bob_pass P.hs P.ht P.matrix P.bob_matrix _ P.score_disk P.bob_disk (toTC τ)
    (photonTruncate_positive K hp) (photonTruncate_supported K ρ) e he hτ u v
  let S := P.removed u v
  have hS : MeasurableSet S := (OpticalTilt.measurable_bad _ _ _ _).union
    (OpticalTilt.measurable_bad _ _ _ _)
  have hc := integrable_expansion (n := n) (by omega)
    (show ∀ᵐ X ∂truncatedMeasure n η, X ∈ matrixBall from
      (ae_restrict_mem (measurableSet_truncatedDomain η)).mono
        (fun _ hx => truncatedDomain_subset_matrixBall h1 hx)) hi
  refine ⟨b,⟨hi,h2,hb,?_⟩,?_⟩
  · rw [← integral_add_compl hS hc]
    exact ((physicalEveEquiv n).injective hx).symm
  let x := canonicalInput n K (toTC τ)
  let y := physicalEveEquiv n (piece n η b Sᶜ)
  have hm : totalTrace (sampleMeasure n m) (P.field N e he K (x-y)) ≤
      exclusionBudget n K η u v := by
    rw [totalTrace,(P.field_facts N e he K (x-y)).2]
    exact hd.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral h2 (Eventually.of_forall (fun _ => sq_nonneg _))).trans hb)
      (by positivity))
  exact field_triangle (P.actual_integrable N)
    (capped_integrable (P.field_facts N e he K x).1)
    (capped_integrable (P.field_facts N e he K y).1)
    (P.physical_gap N e he K) (P.recovered_gap N e he K x y hm)

end CVQKD.Discrete
