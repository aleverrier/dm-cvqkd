import CVQKD.Discrete.Protocol.Security
import CVQKD.Discrete.Protocol.FilterFields
import CVQKD.Discrete.Protocol.SpectralRatio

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

open CVQKD.VirtualSymmetry CVQKD.Purification CVQKD.Channels CVQKD.Fock CVQKD.Heterodyne CVQKD.Operator CVQKD.Resolution
variable {n m K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)

/-- A finite-key bound for each attack. The remaining smoothing cost is
displayed in the conclusion. Its domination and approximation estimates
must still be supplied for any proposed numerical rate. -/
theorem Tests.key_length (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ)
    (R : FiniteClassicalKernel (Sample n m) ((Z × Z) × J))
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → Z → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks (J × V × Tag) E))
    (ell syndrome verification : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^verification) {cdf b₀ ε : ℝ} (hc : 0 < cdf) (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b₀ - Real.logb 2 cdf - (syndrome : ℝ) -
      (verification : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    let a := (cdf * (2 : ℝ)^b₀) * (2 : ℝ)^(syndrome+verification) / (2 : ℝ)^(2*n)
    let B := verified R w hw tag
    ∃ b, Tests.isExpansion N C M K η b ∧
      jointError p h (rawPair B (sampleMeasure n m) (dataField P.score C M N)) abort ≤
        ((2 : ℝ)^verification)⁻¹ + P.bound K η u v + P.residual N e he B K η u v b a + ε/2 := by
  let a := (cdf * (2 : ℝ)^b₀) * (2 : ℝ)^(syndrome+verification) / (2 : ℝ)^(2*n)
  obtain ⟨b,hb,hmain⟩ := P.security N e he hn h0 h1 herr u v R w hw tag hv p hp h hh abort
    (by unfold a; positivity : 0 ≤ a)
  rw [hkey,htag,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at hmain
  exact ⟨b,hb,hmain.trans (add_le_add le_rfl
    (manuscript_key_length_pa_bound ell n syndrome verification cdf b₀ ε hc hε hlen))⟩

end CVQKD.Discrete
