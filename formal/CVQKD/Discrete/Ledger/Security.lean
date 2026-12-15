import CVQKD.Discrete.Ledger.Domain
import CVQKD.Discrete.Ledger.Allocate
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
variable {C : Constellation m} {M : Mixing m} (P : Tests 100000000 m C M)
  (N : BlockChannel 100000000 E) [SeparableSpace E]
  {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] [Nonempty Key] {q : Quantization}

/-- Conditional instantiation of the symbolic security bound. In particular
the sampler, energy and retained-domain inequalities are premises. -/
theorem Tests.ledger_security {K ell : ℕ} {η u b c a x : ℝ}
    (hK : 123163948 ≤ K) (hK' : K ≤ 123182827)
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) (hu : 47.77911 ≤ u)
    (hc : 0 ≤ c) (hb : b ≤ c * 0.6931471803) (hx : 0 < x) (hx' : x < 1)
    (hlen : (ell:ℝ) ≤ 200000000 - (85 + (c + (a - 19 / x - 2))) -
      151906194 - 36 - 2 * 41)
    (hL : frameConstant 100000000 (samplingMap C M) ≤ Real.exp b)
    (hq : P.q K ≤ Real.exp (-58.05189))
    (hB : P.bob.exponent P.t + 125 ≤ 25000000)
    (hf : FixedTilt 100000000 η b a x (P.archivedDomain u))
    (D : Code 100000000 m 151906194 q)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets 100000000 → Tag)
    (hv : TwoUniversal w tag) (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → RawTargets 100000000 → Key) (hh : TwoUniversal p h)
    (htag : Fintype.card Tag = 2^36) (hkey : Fintype.card Key = 2^ell) :
    DiscreteSecurity C N D P.score w hw tag p h (1/10^10) := by
  have he := (benchmark_budget hK hK' hη hη').1
  have hl := benchmark_length a x hK hK' hη hη' hc hb hL (sampling_ne_zero C M) hlen
  have hi : FixedTilt 100000000 η b a x (P.removed u 124)ᶜ := by
    intro Λ hΛ h
    exact hf Λ hΛ (P.revised_subset (by norm_num) (by norm_num only [Nat.cast_ofNat]; linarith only [hB])
      (truncatedDomain_subset_matrixBall (by linarith : η < 1) hΛ) h)
  have ht := P.refined_security N D (by norm_num) (by linarith : 0 < η) (by linarith)
    (by norm_num : 0 < 600000) he u 124
    (by unfold revisedThreshold; positivity : 0 < revisedThreshold a x)
    (by unfold revisedTail; positivity : 0 ≤ revisedTail b) (hi.revised hx hx')
    w hw tag hv p hp h hh ell 36 hkey htag (by norm_num [ledgerPA] : 0 < ledgerPA)
    (by simpa only [Nat.cast_ofNat] using hl)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ht
  exact ⟨h₁,h₂,h₃,h₄,h₅.trans (benchmark_distance P hK hK' hη hη' hu hL hq)⟩

end CVQKD.Discrete
