import CVQKD.Discrete.Matching.Leakage
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete


open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
open CVQKD.Purification CVQKD.Channels CVQKD.Operator CVQKD.Resolution
variable {V Tag Key F A : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F] [Fintype A]
  [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)

/-- The remaining approximation error concerns the honest record *before*
the fixed binary code, decoder and verification. The physical left side
uses the unrestricted attack, the actual code and both public seeds. -/
theorem Tests.coded_key_length (D : Code n m t q) (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks (Public n t q V Tag) E))
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {cdf b₀ ε : ℝ} (hc : 0 < cdf) (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b₀ - Real.logb 2 cdf - (t : ℝ) -
      (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    let B := D.checked P.score w hw tag
    ∃ b, Tests.isExpansion N C M K η b ∧
      jointError p h (rawPair B (sampleMeasure n m) (fullData C N)) abort ≤
        ((2 : ℝ)^r)⁻¹ + P.bound K η u v +
          cellCost D.blocks q (P.keptField N e he K η u v b) (cdf * (2 : ℝ)^b₀) + ε/2 := by
  obtain ⟨b,hb,hmain⟩ := P.matching_key_length N e he hn h0 h1 herr u v (D.kernel P.score)
    (D.match_pass P.score) w hw tag hv p hp h hh abort ell t r hkey htag hc hε hlen
  let y := physicalEveEquiv n (piece n η b (P.removed u v)ᶜ)
  have hg : Integrable (P.keptField N e he K η u v b) (sampleMeasure n m) :=
    (P.field_facts N e he K y).1
  have hd := D.cell_smoothing P.score w hw tag (by positivity : 0 ≤ cdf * (2 : ℝ)^b₀)
    r htag hg (Eventually.of_forall (fun z => output_pos P.score _ _ _ y z))
  exact ⟨b,hb,hmain.trans (add_le_add (add_le_add le_rfl hd) le_rfl)⟩

end CVQKD.Discrete
