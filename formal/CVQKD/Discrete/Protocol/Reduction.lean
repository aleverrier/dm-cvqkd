import CVQKD.Discrete.Protocol.Parameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels
  CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
variable {C : Constellation m} {M : Mixing m} (P : Tests n m C M) (N : BlockChannel n E)

variable (e : E) (he : ‖e‖ = 1)

def Tests.field (K : ℕ) (x : Joint n (CanonicalCopy n)) : Sample n m → HermitianTC E :=
  outputField P.score (samplingMap C M) (recoveryInstrument K (source_positive C M N) e he)
    (fixedEnsemble n K).unitary x

theorem Tests.field_facts (K : ℕ) (x : Joint n (CanonicalCopy n)) :
    Integrable (P.field N e he K x) (sampleMeasure n m) ∧
    (∫ z, realTrace (P.field N e he K x z) ∂sampleMeasure n m) =
      retainedMass P.score (samplingMap C M)
        (recoveryChannel n K (toTC (photonTruncate K (sourceInput C M N))) e)
        (fixedEnsemble n K).unitary x := by
  apply output_integral
  exact (closed_recovered_two_mode P.score P.hs P.matrix _ P.score_disk _
    (photonTruncate_positive K (source_positive C M N)) (photonTruncate_supported K _)
      e he x).1

def Tests.keptField (K : ℕ) (η u v : ℝ) (b : ParameterMatrix → ℂ) :=
  P.field N e he K (physicalEveEquiv n (piece n η b (P.removed u v)ᶜ))

def Tests.isExpansion (N : BlockChannel n E) (C : Constellation m) (M : Mixing m)
    (K : ℕ) (η : ℝ) (b : ParameterMatrix → ℂ) : Prop :=
  Integrable b (truncatedMeasure n η) ∧
  Integrable (fun X => ‖b X‖ ^ 2) (truncatedMeasure n η) ∧
  (∫ X, ‖b X‖ ^ 2 ∂truncatedMeasure n η) ≤ 1 / (1 - errorBound n K η) ∧
  (∫ X, b X • normalizedCoherent n X ∂truncatedMeasure n η) =
    canonicalVector n K (inputMarginal n K (toTC (photonTruncate K (sourceInput C M N))))

variable [SeparableSpace E]

theorem Tests.actual_integrable :
    Integrable (dataField P.score C M N) (sampleMeasure n m) :=
  integrable_read P.score _ P.hs P.matrix P.score_disk _

/-- Finite-block reduction on Alice's actual word, Bob's heterodyne outcome
and the entire channel output retained by Eve. The right-hand field is a
coherent superposition restricted to the surviving covariance region. -/
theorem Tests.reduction (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ) :
    ∃ b, Tests.isExpansion N C M K η b ∧
      (∫ z, ‖dataField P.score C M N z - P.keptField N e he K η u v b z‖
        ∂sampleMeasure n m) ≤ P.bound K η u v := by
  let ρ := sourceInput C M N
  let τ := photonTruncate K ρ
  let D := recoveryInstrument K (source_positive C M N) e he
  let Φ := postMap P.score (samplingMap C M) D (fixedEnsemble n K).unitary
  let x := canonicalInput n K (toTC τ)
  let f := dataField P.score C M N
  let g := P.field N e he K x
  let μ := sampleMeasure n m
  have hp := source_positive C M N
  have hτ : (trace (toTC τ)).re ≤ 1 :=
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
  let y := physicalEveEquiv n (piece n η b Sᶜ)
  let d := (Real.exp (-u) + Real.exp (-v)) * (1 / (1 - errorBound n K η))
  have hg : Integrable g μ := (P.field_facts N e he K x).1
  have hfg : (∫ z, ‖f z - g z‖ ∂μ) ≤ P.truncation K := by
    have hg' : g = fun z => readDensity P.score (samplingMap C M) z τ :=
      output_canonical _ _ K hp e he
    rw [hg']
    exact P.cutoff_distance N K
  have hm := trace_budget f g (P.actual_integrable N) hg
    (dataField_mass P.score C M N (P.actual_integrable N)) hfg
  have hm' : (∫ z, realTrace (P.field N e he K (x-y) z) ∂μ) ≤ d := by
    rw [(P.field_facts N e he K (x-y)).2]
    exact hd.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral h2 (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).trans hb)
      (by positivity))
  let e' := physicalEveEquiv n (opticalCoherent 0)
  have he' : ‖e'‖ = 1 := by simp [e',opticalCoherent_norm]
  exact field_triangle (P.actual_integrable N) hg (P.field_facts N e he K y).1 hfg
    (readout_distance μ Φ (postMap_positive _ _ D _) e' he' x y
       (fun w => (P.field_facts N e he K w).1) hm hm')

end CVQKD.Discrete
