import CVQKD.Channels.SourceConvergence
import CVQKD.Parallel.SourceReplacement.Coordinates

/-! Direct mixed-state prepare-and-measure bridge for whole-block Schrödinger
CPTP maps into Bob and arbitrary complete separable Eve. All states and record
densities are the actual trace-class operators; no dilation is supplied. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A channel of the full transmitted block, retaining Bob and Eve. The map
may couple every signal and produce arbitrary mixed or infinite-rank output. -/
abbrev BlockChannel (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :=
  SchrodingerCPTP (Space (Fin n)) (EveSpace (Occupation (Fin n)) E)

/-- Actual source action regrouped into the established AB/Eve input space. -/
def mixedAttackedState (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    HermitianTC (EveSpace (Occupation (ABModes n)) E) :=
  sandwichMap (abEveSplit (E := E) n).symm.toLinearIsometry.toContinuousLinearMap (sourceState n p N)

theorem mixedAttackedState_positive (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    Positive (mixedAttackedState n p N) :=
  sandwichMap_positive _ (sourceState_positive n p N)

theorem mixedAttackedState_regroup (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    sandwichMap (abEveSplit (E := E) n).toLinearIsometry.toContinuousLinearMap
      (mixedAttackedState n p N) = sourceState n p N := by
  rw [mixedAttackedState, sandwichMap_comp]
  have he : (abEveSplit (E := E) n).toLinearIsometry.toContinuousLinearMap ∘L
      (abEveSplit (E := E) n).symm.toLinearIsometry.toContinuousLinearMap = 1 := by
    ext v : 1
    exact (abEveSplit (E := E) n).apply_symm_apply v
  rw [he]
  apply operator_injective
  simp only [sandwichMap_operator, sandwich, adjoint_one]
  ext v : 1
  simp only [comp_apply, one_apply_eq_self]

@[simp] theorem mixedAttackedState_trace (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    realTrace (mixedAttackedState n p N) = 1 := by
  have h := congrArg Complex.re (trace_isometry
    (abEveSplit (E := E) n).symm.toLinearIsometry (toTC (sourceState n p N)))
  change realTrace (mixedAttackedState n p N) = realTrace (sourceState n p N) at h
  exact h.trans (sourceState_trace n p N)

/-- The requested retained Bob/Eve operator identity after Alice's actual
heterodyne, including its ordinary-volume pi normalization. -/
theorem mixed_alice_density (n : ℕ) (p : Parameter) (N : BlockChannel n E) (x : Outcome n) :
    (Real.pi ^ n)⁻¹ • sandwichMap (eveBra (opticalCoherent x))
      (sandwichMap (abEveSplit (E := E) n).toLinearIsometry.toContinuousLinearMap
        (mixedAttackedState n p N)) =
      aliceDensity n p x • N.hermitian (rankOneHermitian (opticalCoherent (preparation n p x))) := by
  rw [mixedAttackedState_regroup, sourceState_alice, smul_smul]
  simp only [aliceDensity, aliceBra_source, norm_smul, opticalCoherent_norm,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem mixed_record_bra (n : ℕ) (z : Records n) :
    (eveBra (E := E) (opticalCoherent (recordAmplitude n z.1 z.2))) ∘L
      (abEveSplit (E := E) n).symm.toLinearIsometry.toContinuousLinearMap =
      (eveBra (opticalCoherent (conjugateRecord n z.2))) ∘L
        eveBra (opticalCoherent z.1) := by
  ext v : 1
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [recordAmplitude_eq_pack, ← sequential_bra, (abEveSplit (E := E) n).apply_symm_apply]

/-- Bob's actual heterodyne conditional Eve operator after a prepared state. -/
def preparedDensity (n : ℕ) (N : BlockChannel n E) (m y : Outcome n) : HermitianTC E :=
  sandwichMap (eveBra (opticalCoherent (conjugateRecord n y)))
    (N.hermitian (rankOneHermitian (opticalCoherent m)))

def mixedPMDensity (n : ℕ) (p : Parameter) (N : BlockChannel n E) (z : Records n) : HermitianTC E :=
  (aliceDensity n p z.1 * (Real.pi ^ n)⁻¹) • preparedDensity n N (preparation n p z.1) z.2

def mixedModulationDensity (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (z : Records n) : HermitianTC E :=
  (gaussianDensity n (modulationVariance p) z.1 * (Real.pi ^ n)⁻¹) • preparedDensity n N z.1 z.2

theorem mixedPMDensity_change (n : ℕ) (p : Parameter) (N : BlockChannel n E) (z : Records n) :
    mixedPMDensity n p N z = p.val ^ (2 * n) •
      mixedModulationDensity n p N (recordPreparation n p z) := by
  simp only [mixedPMDensity, mixedModulationDensity, recordPreparation_apply,
    density_change, smul_smul, mul_assoc]

/-- Exact equality of the full ordinary-volume optical-record/Eve density,
including both pi factors, record conjugations, and arbitrary mixed output. -/
theorem mixed_sourceReplacement_density (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    rawDensity n (mixedAttackedState n p N) = mixedPMDensity n p N := by
  funext z
  rw [rawDensity, mixedAttackedState, sandwichMap_comp, mixed_record_bra,
    ← sandwichMap_comp, sourceState_alice, map_smul, smul_smul]
  simp only [mixedPMDensity, preparedDensity, aliceDensity, aliceBra_source,
    norm_smul, opticalCoherent_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [pow_mul, pow_two, mul_pow, mul_inv_rev]
  ring

theorem mixedPMDensity_positive (n : ℕ) (p : Parameter) (N : BlockChannel n E) (z : Records n) :
    Positive (mixedPMDensity n p N z) := by
  rw [← mixed_sourceReplacement_density]
  exact rawDensity_positive n (mixedAttackedState_positive n p N) z

theorem mixedModulationDensity_positive (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (z : Records n) : Positive (mixedModulationDensity n p N z) :=
  (sandwichMap_positive _ (N.hermitian_positive (rankOneHermitian_positive _))).smul
    (mul_nonneg (gaussianDensity_nonneg n (modulationVariance_pos p) _) (by positivity))

variable [SeparableSpace E]

theorem integrable_mixedPMDensity (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    Integrable (mixedPMDensity n p N) (recordMeasure n) := by
  rw [← mixed_sourceReplacement_density]
  exact integrable_rawDensity n _

theorem integral_mixedPMDensity_trace (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    (∫ z, realTrace (mixedPMDensity n p N z) ∂recordMeasure n) = 1 := by
  rw [← mixed_sourceReplacement_density, recordMeasure,
    integral_rawDensity_trace n (mixedAttackedState_positive n p N), mixedAttackedState_trace]

theorem integrable_mixedModulationDensity (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    Integrable (mixedModulationDensity n p N) (recordMeasure n) := by
  apply (integrable_transport_iff (E := E) (c := p.val ^ (2 * n)) (recordPreparation n p)
    (recordMeasure n) (recordMeasure n) (pow_pos p.pos _) (recordPreparation_map_volume n p)
    (mixedModulationDensity n p N)).mp
  simpa only [← mixedPMDensity_change] using integrable_mixedPMDensity n p N

theorem weighted_mixedPMDensity_integrable (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (w : Records n → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Integrable (fun z => w z • mixedPMDensity n p N z) (recordMeasure n) := by
  apply (integrable_mixedPMDensity n p N).norm.mono'
    (hw.aestronglyMeasurable.smul (integrable_mixedPMDensity n p N).aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    change ‖w z • mixedPMDensity n p N z‖ ≤ ‖mixedPMDensity n p N z‖
    rw [norm_smul, Real.norm_of_nonneg (hw0 z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw1 z)

omit [SeparableSpace E] in
theorem mixed_weighted_coordinate_identity (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (w : Records n → ℝ) :
    (fun z => p.val ^ (2 * n) •
      (w ((recordPreparation n p).symm (recordPreparation n p z)) •
        mixedModulationDensity n p N (recordPreparation n p z))) =
      (fun z => w z • mixedPMDensity n p N z) := by
  funext z
  rw [(recordPreparation n p).symm_apply_apply, mixedPMDensity_change, smul_comm]

theorem weighted_mixedModulationDensity_integrable (n : ℕ) (p : Parameter)
    (N : BlockChannel n E) (w : Records n → ℝ)
    (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Integrable (fun z => w ((recordPreparation n p).symm z) • mixedModulationDensity n p N z)
      (recordMeasure n) := by
  apply (integrable_transport_iff (E := E) (c := p.val ^ (2 * n)) (recordPreparation n p)
    (recordMeasure n) (recordMeasure n) (pow_pos p.pos _) (recordPreparation_map_volume n p) _).mp
  rw [mixed_weighted_coordinate_identity]
  exact weighted_mixedPMDensity_integrable n p N w hw hw0 hw1

omit [SeparableSpace E] in
theorem mixed_sourceReplacement_nativePM (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (w : Records n → ℝ) :
    densityIntegral (fun z => w z • rawDensity n (mixedAttackedState n p N) z) (recordMeasure n) =
      densityIntegral (fun z => w ((recordPreparation n p).symm z) •
        mixedModulationDensity n p N z) (recordMeasure n) := by
  rw [mixed_sourceReplacement_density]
  calc
    _ = densityIntegral (fun z => p.val ^ (2 * n) •
        (w ((recordPreparation n p).symm (recordPreparation n p z)) •
          mixedModulationDensity n p N (recordPreparation n p z))) (recordMeasure n) :=
      congrArg (fun f => densityIntegral f (recordMeasure n))
        (mixed_weighted_coordinate_identity n p N w).symm
    _ = _ := densityIntegral_transport (E := E) (c := p.val ^ (2 * n)) (recordPreparation n p)
      (recordMeasure n) (recordMeasure n) (pow_pos p.pos _) (recordPreparation_map_volume n p)
      (fun z : Records n => w ((recordPreparation n p).symm z) • mixedModulationDensity n p N z)

/-- The full weighted densities are integrable in both record conventions,
and their actual retained-Eve operator integrals agree. -/
theorem mixed_sourceReplacement_classicalProcessing (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (w : Records n → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Integrable (fun z => w z • rawDensity n (mixedAttackedState n p N) z) (recordMeasure n) ∧
    Integrable (fun z => w ((recordPreparation n p).symm z) • mixedModulationDensity n p N z)
      (recordMeasure n) ∧
    densityIntegral (fun z => w z • rawDensity n (mixedAttackedState n p N) z) (recordMeasure n) =
      densityIntegral (fun z => w ((recordPreparation n p).symm z) •
        mixedModulationDensity n p N z) (recordMeasure n) := by
  refine ⟨?_, weighted_mixedModulationDensity_integrable n p N w hw hw0 hw1,
    mixed_sourceReplacement_nativePM n p N w⟩
  rw [mixed_sourceReplacement_density]
  exact weighted_mixedPMDensity_integrable n p N w hw hw0 hw1

end CVQKD.Channels
