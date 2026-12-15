import CVQKD.Discrete.Protocol.Flags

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
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000


theorem output_integral (D : Instrument H J E) (U : J → ModeUnitary n)
    (ψ : Joint n H) (hi : Integrable (retainedDensity T L D.map U ψ)) :
    Integrable (outputField T L D U ψ) (sampleMeasure n m) ∧
      (∫ z, realTrace (outputField T L D U ψ z) ∂sampleMeasure n m) =
        retainedMass T L D.map U ψ := by
  let f := fun z => realTrace (outputField T L D U ψ z)
  have hn (z) : 0 ≤ f z := (output_pos T L D U ψ z).trace_nonneg
  have hm : StronglyMeasurable f :=
    (traceCLM (H := E)).continuous.comp_stronglyMeasurable (measurable_output T L D U ψ)
  have hp (y : Outcome n) : 0 ≤ retainedDensity T L D.map U ψ y := by
    rw [← output_trace]
    exact Finset.sum_nonneg (fun _ _ => hn _)
  have h : (∫⁻ z, ENNReal.ofReal (f z) ∂sampleMeasure n m) =
      ENNReal.ofReal (retainedMass T L D.map U ψ) := by
    rw [sampleMeasure,lintegral_smul_measure,smul_eq_mul,
      lintegral_prod _ hm.measurable.ennreal_ofReal.aemeasurable, retainedMass,
      ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall hp)]
    congr 1
    apply lintegral_congr
    intro y
    rw [lintegral_count,tsum_fintype,← output_trace, ENNReal.ofReal_sum_of_nonneg
      (fun r _ => hn (y,r))]
  have hf : Integrable f (sampleMeasure n m) :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hn)).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hn)] at h
  exact ⟨hf.mono' (measurable_output T L D U ψ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => (output_pos T L D U ψ z).traceNorm_eq.le),
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn)
      (mul_nonneg (by positivity) (integral_nonneg hp))).mp h⟩

def recoveryInstrument (K : ℕ) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ)
    (e : E) (he : ‖e‖ = 1) : Instrument (CanonicalCopy n) (Flag n K) E where
  map := recoveryChannel n K (toTC (photonTruncate K ρ)) e
  pos := recoveryChannel_positive _ (photonTruncate_positive K hp)
    (photonTruncate_supported K ρ) e he
  tr := recoveryChannel_trace _ (photonTruncate_positive K hp)
    (photonTruncate_supported K ρ) e he

theorem output_canonical (K : ℕ) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ)
    (e : E) (he : ‖e‖ = 1) :
    outputField T L (recoveryInstrument K hp e he) (fixedEnsemble n K).unitary
      (canonicalInput n K (toTC (photonTruncate K ρ))) =
      fun z => readDensity T L z (photonTruncate K ρ) := by
  funext ⟨y,r⟩
  rw [output_eq,readDensity_eq]
  by_cases hz : y ∈ T.accepted r
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
    apply operator_injective
    change (toTC _).val = (toTC _).val
    rw [map_sum]
    exact congrArg Subtype.val (canonical_sample_sum L (toTC (photonTruncate K ρ))
      (photonTruncate_positive K hp) (photonTruncate_supported K ρ) e he r y)
  · simp [hz]

end CVQKD.Discrete
