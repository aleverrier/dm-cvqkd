import CVQKD.Discrete.Projection.Extract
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

variable {V Tag Key F A : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F] [Fintype A]
  [DecidableEq Tag] [DecidableEq Key] [Nonempty Key] {q : Quantization} {t : ℕ}

variable [Nontrivial E]

theorem Tests.filter_security (D : Code n m t q) (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hcost : FilterTest n η R δ (P.removed u v)ᶜ)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks (Public n t q V Tag) E))
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) -
      Real.logb 2 (comparisonFactor n K η R (samplingMap C M)) -
      (t : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    let B := D.checked P.score w hw tag
    jointError p h (rawPair B (sampleMeasure n m) (fullData C N)) abort ≤
      ((2 : ℝ)^r)⁻¹ + P.loss K η u v δ + ε/2 := by
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let e := (‖x‖⁻¹ : ℝ) • x
  have he : ‖e‖ = 1 := by simp [e,norm_smul,hx]
  obtain ⟨f,hi,hq,hm,hc,hdist⟩ := P.cell_witness N e he hn D.blocks q h0 h1 herr
    u v hR hd hcost
  exact P.extract_from_cells N D
    (comparisonFactor_pos hn h0 h1 herr hR (sampling_ne_zero C M)) hi hq hm hc hdist
    w hw tag hv p hp h hh abort ell r hkey htag hε hlen

/-- Finite-block joint-key security for the discrete prepare-and-measure
protocol. The only parameter-region optimization uses an explicit real
function of a two-by-two matrix. There is no state smoothing input. -/
theorem Tests.thermal_security (D : Code n m t q) (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hcost : ThermalTest n η R δ (P.removed u v)ᶜ)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks (Public n t q V Tag) E))
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) -
      Real.logb 2 (comparisonFactor n K η R (samplingMap C M)) -
      (t : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    let B := D.checked P.score w hw tag
    jointError p h (rawPair B (sampleMeasure n m) (fullData C N)) abort ≤
      ((2 : ℝ)^r)⁻¹ + P.loss K η u v δ + ε/2 :=
  P.filter_security N D hn h0 h1 herr u v hR hd hcost.check
    w hw tag hv p hp h hh abort ell r hkey htag hε hlen

end CVQKD.Discrete
