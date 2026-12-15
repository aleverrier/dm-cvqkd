import CVQKD.Discrete.Matching.Matched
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

/-- The residual is evaluated on the matching branches of the surviving coherent integral, before
the privacy-amplification seed is drawn. -/
def Tests.matchingCost (R : FiniteClassicalKernel (Sample n m) ((Z × Z) × J))
    (K : ℕ) (η u v : ℝ) (b : ParameterMatrix → ℂ) (a : ℝ) :=
  smoothingCost (correctRaw R (sampleMeasure n m)
    (P.keptField N e he K η u v b)) a

theorem Tests.matching_security (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ)
    (R : FiniteClassicalKernel (Sample n m) ((Z × Z) × J))
    (hpass : ∀ z j x, x ∉ scoreEvent P.score → R.weight ((z,z),j) x = 0)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → Z → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks (J × V × Tag) E)) {a : ℝ} (ha : 0 ≤ a) :
    let B := verified R w hw tag
    ∃ b, Tests.isExpansion N C M K η b ∧
      jointError p h (rawPair B (sampleMeasure n m) (fullData C N)) abort ≤
        (Fintype.card Tag : ℝ)⁻¹ + P.bound K η u v + P.matchingCost N e he B K η u v b a +
          (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a) := by
  obtain ⟨b,hb,hd⟩ := P.reduction N e he hn h0 h1 herr u v
  have hi := P.actual_integrable N
  rw [← restrict_fullData C M N P.score] at hd hi
  refine ⟨b,hb,?_⟩
  let y := physicalEveEquiv n (piece n η b (P.removed u v)ᶜ)
  have hg : Integrable (P.keptField N e he K η u v b) (sampleMeasure n m) :=
    (P.field_facts N e he K y).1
  have hsupp : ∀ z j x, x ∉ scoreEvent P.score →
      (verified R w hw tag).weight ((z,z),j) x = 0 := by
    intro z j x hx
    simp only [verified, hpass z j.1 x hx, zero_mul]
  exact matching_extraction (verified R w hw tag) (integrable_fullData C N)
    (Eventually.of_forall (fullData_positive C N)) (fullData_mass C N).le
    (scoreEvent P.score) hsupp hi hg (Eventually.of_forall (fun z => output_pos P.score _ _ _ y z))
    hd (by positivity) (verified_errors R w hw tag hv) p hp h hh abort ha

/-- A finite-key bound for each attack. The remaining smoothing cost is
displayed in the conclusion. Its domination and approximation estimates
must still be supplied for any proposed numerical rate. -/
theorem Tests.matching_key_length (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ)
    (R : FiniteClassicalKernel (Sample n m) ((Z × Z) × J))
    (hpass : ∀ z j x, x ∉ scoreEvent P.score → R.weight ((z,z),j) x = 0)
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
      jointError p h (rawPair B (sampleMeasure n m) (fullData C N)) abort ≤
        ((2 : ℝ)^verification)⁻¹ + P.bound K η u v + P.matchingCost N e he B K η u v b a + ε/2 := by
  let a := (cdf * (2 : ℝ)^b₀) * (2 : ℝ)^(syndrome+verification) / (2 : ℝ)^(2*n)
  obtain ⟨b,hb,hmain⟩ := P.matching_security N e he hn h0 h1 herr u v R hpass w hw tag hv p hp h hh abort
    (by unfold a; positivity : 0 ≤ a)
  rw [hkey,htag,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at hmain
  exact ⟨b,hb,hmain.trans (add_le_add le_rfl
    (manuscript_key_length_pa_bound ell n syndrome verification cdf b₀ ε hc hε hlen))⟩

end CVQKD.Discrete
