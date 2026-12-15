import CVQKD.Discrete.Protocol.Smoothing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete


variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]

def jointError (p : F → ℝ) (h : F → Z → Key)
    (ρ : Z × Z → HermitianTC (Blocks J E)) (abort : A → HermitianTC (Blocks J E)) :=
  (1 / 2 : ℝ) * ‖withAbort abort (publicJointBlocks p h ρ) -
    withAbort abort (publicJointIdealBlocks p h ρ)‖

/-- All public blocks and identical abort branches are retained. The
verification tag and seed occur inside J when verification is composed. -/
theorem joint_extraction {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (R : FiniteClassicalKernel X ((Z × Z) × J))
    {f g : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (hq : ∀ᵐ x ∂μ, Positive (g x))
    (hm : (∫ x, realTrace (f x) ∂μ) ≤ 1) {d δ a : ℝ}
    (hd : (∫ x, ‖f x - g x‖ ∂μ) ≤ d)
    (hδ : 0 ≤ δ) (he : ∀ x, ∑ i, errorWeight i * R.weight i x ≤ δ)
    (p : F → ℝ) (hw : ProbabilityWeights p) (h : F → Z → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks J E)) (ha : 0 ≤ a) :
    jointError p h (rawPair R μ f) abort ≤
      δ + d + smoothingCost (bobMarginal (rawPair R μ g)) a +
        (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a) := by
  rw [jointError,withAbort_distance]
  have hpos := rawPair_positive R hf hp
  have hc := (publicMismatchMass_le p hw h _ hpos).trans (raw_mismatch R hf hp hm hδ he)
  have hext := approximation_cost p hw h _ _ d ((raw_contraction R hf hg hp hq).trans hd)
  have hs := smoothed_extraction p hw h hh (bobMarginal (rawPair R μ g)) ha
  exact (publicJoint_distance_le p hw h _ hpos).trans (by linarith)

open CVQKD.VirtualSymmetry CVQKD.Purification CVQKD.Channels CVQKD.Fock CVQKD.Heterodyne CVQKD.Operator CVQKD.Resolution
variable {n m K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)

/-- The residual is evaluated on the surviving coherent integral, before
the privacy-amplification seed is drawn. -/
def Tests.residual (R : FiniteClassicalKernel (Sample n m) ((Z × Z) × J))
    (K : ℕ) (η u v : ℝ) (b : ParameterMatrix → ℂ) (a : ℝ) :=
  smoothingCost (bobMarginal (rawPair R (sampleMeasure n m)
    (P.keptField N e he K η u v b))) a

theorem Tests.security (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ)
    (R : FiniteClassicalKernel (Sample n m) ((Z × Z) × J))
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → Z → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks (J × V × Tag) E)) {a : ℝ} (ha : 0 ≤ a) :
    let B := verified R w hw tag
    ∃ b, Tests.isExpansion N C M K η b ∧
      jointError p h (rawPair B (sampleMeasure n m) (dataField P.score C M N)) abort ≤
        (Fintype.card Tag : ℝ)⁻¹ + P.bound K η u v + P.residual N e he B K η u v b a +
          (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a) := by
  obtain ⟨b,hb,hd⟩ := P.reduction N e he hn h0 h1 herr u v
  have hi := P.actual_integrable N
  refine ⟨b,hb,?_⟩
  let y := physicalEveEquiv n (piece n η b (P.removed u v)ᶜ)
  have hg : Integrable (P.keptField N e he K η u v b) (sampleMeasure n m) :=
    (P.field_facts N e he K y).1
  apply joint_extraction (verified R w hw tag) hi hg _ _
    (dataField_mass P.score C M N hi) hd (by positivity) (verified_errors R w hw tag hv)
    p hp h hh abort ha
  · exact Eventually.of_forall (fun z => read_positive P.score _ z (source_positive C M N))
  · exact Eventually.of_forall (fun z => output_pos P.score _ _ _ y z)

end CVQKD.Discrete
