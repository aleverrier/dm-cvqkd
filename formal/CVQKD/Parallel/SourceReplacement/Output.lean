import CVQKD.Parallel.SourceReplacement.Regrouping
import CVQKD.Parallel.SourceReplacement.Law
import CVQKD.Heterodyne.Density
import CVQKD.TraceClass.PositiveSeries
import CVQKD.TraceClass.PositiveIntegral

/-! Source replacement through every whole-block isometry into Bob and arbitrary
separable Eve, in the original ordinary-volume trace-class density model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An arbitrary isometry of the entire transmitted optical block, retaining E.
It may couple every signal; there is no Gaussian or energy-preservation premise. -/
abbrev BlockAttack (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] := Space (Fin n) →ₗᵢ[ℂ] EveSpace (Occupation (Fin n)) E

/-- The actual attacked vector, regrouped into the pre-existing AB/Eve space. -/
def attackedSource (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    EveSpace (Occupation (ABModes n)) E :=
  (abEveSplit n).symm (onTransmitted n A.toContinuousLinearMap (source n p))

@[simp] theorem attackedSource_norm (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    ‖attackedSource n p A‖ = 1 := by
  rw [attackedSource, (abEveSplit (E := E) n).symm.norm_map, onTransmitted_norm, source_norm]

/-- Equality after Alice's measurement retains Bob and the full adversary. -/
theorem aliceBra_attackedSource (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (x : Outcome n) :
    eveBra (opticalCoherent x) (abEveSplit n (attackedSource n p A)) =
      (conditionalScalar n p x : ℂ) • A (opticalCoherent (preparation n p x)) := by
  rw [attackedSource, (abEveSplit (E := E) n).apply_symm_apply]
  have h := congrArg (fun f => f (source n p))
    (aliceBra_commutes_blockMap n A.toContinuousLinearMap (opticalCoherent x))
  simpa only [ContinuousLinearMap.comp_apply, aliceBra_source, map_smul,
    LinearIsometry.coe_toContinuousLinearMap] using h

/-- The actual Alice record law is unchanged by the whole-block isometry. -/
theorem attacked_aliceDensity (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (x : Outcome n) :
    (Real.pi ^ n)⁻¹ *
      ‖eveBra (opticalCoherent x) (abEveSplit n (attackedSource n p A))‖ ^ 2 =
      aliceDensity n p x := by
  rw [aliceBra_attackedSource, aliceDensity, aliceBra_source]
  simp only [norm_smul, A.norm_map, opticalCoherent_norm]

/-- Bob's optical outcome is conjugate(Y), retaining arbitrary E. -/
def preparedRetained (n : ℕ) (A : BlockAttack n E) (m y : Outcome n) : E :=
  eveBra (opticalCoherent (conjugateRecord n y)) (A (opticalCoherent m))

/-- Exact complete optical-record/Eve vector identity. -/
theorem jointBra_attackedSource (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (z : Outcome n × Outcome n) :
    eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (attackedSource n p A) =
      (conditionalScalar n p z.1 : ℂ) • preparedRetained n A (preparation n p z.1) z.2 := by
  rw [recordAmplitude_eq_pack, ← sequential_bra, aliceBra_attackedSource, map_smul]
  rfl

/-- The original AB/Eve trace-class state sent to the project's heterodyne instrument. -/
def attackedState (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    HermitianTC (EveSpace (Occupation (ABModes n)) E) :=
  rankOneHermitian (attackedSource n p A)

theorem attackedState_positive (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    Positive (attackedState n p A) := rankOneHermitian_positive _

@[simp] theorem attackedState_trace (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    realTrace (attackedState n p A) = 1 := by
  rw [attackedState, rankOneHermitian_trace, attackedSource_norm, one_pow]

/-- PM trace-class density in the manuscript's displayed (X,Y) records. -/
def pmDensity (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (z : Outcome n × Outcome n) : HermitianTC E :=
  (aliceDensity n p z.1 * (Real.pi ^ n)⁻¹) •
    rankOneHermitian (preparedRetained n A (preparation n p z.1) z.2)

/-- PM trace-class density in modulation M and Bob's conjugated record Y. -/
def modulationDensity (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (z : Outcome n × Outcome n) : HermitianTC E :=
  (gaussianDensity n (modulationVariance p) z.1 * (Real.pi ^ n)⁻¹) •
    rankOneHermitian (preparedRetained n A z.1 z.2)

/-- The PM density in displayed records includes the exact real Jacobian. -/
theorem pmDensity_change (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (z : Outcome n × Outcome n) :
    pmDensity n p A z = p.val ^ (2 * n) •
      modulationDensity n p A (preparation n p z.1, z.2) := by
  simp only [pmDensity, modulationDensity, density_change, smul_smul, mul_assoc]

/-- Exact source replacement in the actual full record/Eve trace-class density.
Every π factor is relative to ordinary complex Lebesgue volume on both records. -/
theorem sourceReplacement_density (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    rawDensity n (attackedState n p A) = pmDensity n p A := by
  funext z
  rw [rawDensity, attackedState, sandwichMap_rankOneHermitian, jointBra_attackedSource,
    rankOneHermitian_smul_complex, smul_smul]
  simp only [pmDensity, aliceDensity, aliceBra_source, norm_smul, opticalCoherent_norm,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [pow_mul, pow_two, mul_pow, mul_inv_rev]
  ring

variable [SeparableSpace E]

/-- Integrability is in the project's genuine Hermitian trace norm. -/
theorem integrable_pmDensity (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    Integrable (pmDensity n p A) (volume.prod volume) := by
  rw [← sourceReplacement_density]
  exact integrable_rawDensity n _

omit [SeparableSpace E] in
theorem pmDensity_positive (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (z : Outcome n × Outcome n) : Positive (pmDensity n p A z) := by
  rw [← sourceReplacement_density]
  exact rawDensity_positive n (attackedState_positive n p A) z

/-- Total mass one after the arbitrary block attack and both heterodyne measurements. -/
theorem integral_pmDensity_trace (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    (∫ z, realTrace (pmDensity n p A z) ∂volume.prod volume) = 1 := by
  rw [← sourceReplacement_density,
    integral_rawDensity_trace n (attackedState_positive n p A), attackedState_trace]

omit [SeparableSpace E] in
/-- Equality of the actual positive trace-class density integrals. -/
theorem sourceReplacement_jointOutput (n : ℕ) (p : Parameter) (A : BlockAttack n E) :
    densityIntegral (rawDensity n (attackedState n p A)) (volume.prod volume) =
      densityIntegral (pmDensity n p A) (volume.prod volume) := by
  rw [sourceReplacement_density]

/-- A common classical processing event is represented by its measurable
conditional probability w(x,y), with 0 ≤ w ≤ 1. It may depend on all attacked data. -/
def processedEvent (n : ℕ) (w : Outcome n × Outcome n → ℝ)
    (f : Outcome n × Outcome n → HermitianTC E) : HermitianTC E :=
  densityIntegral (fun z => w z • f z) (volume.prod volume)

/-- Narrow interface for arbitrary common measurable subprobability event weights. -/
theorem weighted_pmDensity_integrable (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Integrable (fun z => w z • pmDensity n p A z) (volume.prod volume) := by
  apply (integrable_pmDensity n p A).norm.mono'
    (hw.aestronglyMeasurable.smul (integrable_pmDensity n p A).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun z => by
    change ‖w z • pmDensity n p A z‖ ≤ ‖pmDensity n p A z‖
    rw [norm_smul, Real.norm_of_nonneg (hw0 z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw1 z)

omit [SeparableSpace E] in
/-- Equality survives common measurable processing without any independence
assumption on the attacked block or its records. -/
theorem sourceReplacement_processed (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) :
    processedEvent n w (rawDensity n (attackedState n p A)) =
      processedEvent n w (pmDensity n p A) := by
  rw [sourceReplacement_density]

/-- Common measurable event processing produces a positive trace-class output. -/
theorem processed_pm_positive (n : ℕ) (p : Parameter) (A : BlockAttack n E)
    (w : Outcome n × Outcome n → ℝ) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    Positive (processedEvent n w (pmDensity n p A)) :=
  densityIntegral_positive (weighted_pmDensity_integrable n p A w hw hw0 hw1)
    (Filter.Eventually.of_forall fun z => (pmDensity_positive n p A z).smul (hw0 z))

end CVQKD.Parallel.SourceReplacement
