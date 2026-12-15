import CVQKD.Parallel.Extraction.LeftoverHashing
import CVQKD.TraceClass.TraceNormBlocks

/-! The literal public-seed state and the finite retained-transcript interface.
All classical flags are actual orthogonal Hilbert blocks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {Z K F E C : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The independent public seed and extracted key are both retained. -/
def publicSeedState (p : F → ℝ) (h : F → Z → K) (ω : Z → HermitianTC E) :
    HermitianTC (Blocks (F × K) E) :=
  diagonalAssembly (fun fk => p fk.1 • pushforward (h fk.1) ω fk.2)

/-- The ideal comparison contains the ACTUAL retained marginal of ω. -/
def publicSeedIdeal (p : F → ℝ) (ω : Z → HermitianTC E) :
    HermitianTC (Blocks (F × K) E) :=
  diagonalAssembly (fun fk => p fk.1 • ((Fintype.card K : ℝ)⁻¹ • ∑ z, ω z))

/-- Exact identity with the ordinary half trace distance of the public-seed state. -/
theorem secrecyDefect_eq_publicSeed (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ω : Z → HermitianTC E) :
    secrecyDefect p h ω = (1 / 2 : ℝ) * ‖publicSeedState p h ω - publicSeedIdeal (K := K) p ω‖ := by
  rw [secrecyDefect_eq, publicSeedState, publicSeedIdeal, ← diagonalAssembly_sub,
    diagonalAssembly_norm]
  simp only [Fintype.sum_prod_type, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (hp.1 _), Finset.mul_sum]

omit [Fintype K] in
theorem pushforward_positive (h : Z → K) (ω : Z → HermitianTC E)
    (hω : ∀ z, Positive (ω z)) (k : K) : Positive (pushforward h ω k) := by
  classical
  unfold pushforward Positive
  rw [map_sum]
  apply ContinuousLinearMap.isPositive_sum
  intro z _
  split_ifs
  · exact hω z
  · exact ContinuousLinearMap.isPositive_zero

theorem publicSeedState_positive (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ω : Z → HermitianTC E) (hω : ∀ z, Positive (ω z)) :
    Positive (publicSeedState p h ω) :=
  diagonalAssembly_positive _ (fun fk => (pushforward_positive (h fk.1) ω hω fk.2).smul (hp.1 fk.1))

/-- Independent seed attachment and hashing preserve the actual retained mass. -/
theorem publicSeedState_trace (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ω : Z → HermitianTC E) :
    realTrace (publicSeedState p h ω) = ∑ z, realTrace (ω z) := by
  simp only [publicSeedState, diagonalAssembly_trace, Fintype.sum_prod_type, map_smul,
    smul_eq_mul, ← Finset.mul_sum, ← map_sum, sum_pushforward]
  rw [← Finset.sum_mul, hp.2, one_mul, map_sum]

variable [Fintype C]

/-- Finite public-transcript approximation uses every transcript block. -/
theorem retained_blockDistance_eq (ω W : Z → C → HermitianTC E) :
    blockNorm (fun z => diagonalAssembly (ω z) - diagonalAssembly (W z)) =
      ∑ z, ∑ c, ‖ω z c - W z c‖ := by
  simp only [blockNorm, ← diagonalAssembly_sub, diagonalAssembly_norm]

/-- Retained finite transcript version. No announcement is discarded and
no transcript size or independent-seed size is added to the coefficient. -/
theorem leftover_hashing_retained_transcript [Nonempty K]
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → C → HermitianTC E) (σ : C → HermitianTC E) (a : ℝ)
    (hω : ∀ z c, Positive (ω z c)) (hσ : ∀ c, Positive (σ c))
    (hσtr : (∑ c, realTrace (σ c)) = 1) (ha : 0 ≤ a)
    (hdom : ∀ z c, Positive (a • σ c - ω z c)) :
    secrecyDefect p h (fun z => diagonalAssembly (ω z)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * a * ∑ z, ∑ c, realTrace (ω z c)) := by
  have hd (z : Z) : Positive (a • diagonalAssembly σ - diagonalAssembly (ω z)) := by
    have he : diagonalAssembly (fun c => a • σ c - ω z c) =
        a • diagonalAssembly σ - diagonalAssembly (ω z) := by
      have hm := (diagonalAssemblyCLM (J := C) (E := E)).map_sub (a • σ) (ω z)
      rw [map_smul] at hm
      simpa only [diagonalAssemblyCLM_apply, Pi.sub_def, Pi.smul_def] using hm
    rw [← he]
    exact diagonalAssembly_positive _ (hdom z)
  have ht : realTrace (diagonalAssembly σ) = 1 := by rw [diagonalAssembly_trace, hσtr]
  have hmain := leftover_hashing p hp h hh (fun z => diagonalAssembly (ω z))
    (diagonalAssembly σ) a (fun z => diagonalAssembly_positive _ (hω z))
    (diagonalAssembly_positive _ hσ) ht ha hd
  simpa only [diagonalAssembly_trace] using hmain


/-- Physical public-seed formulation of the exact tight leftover-hashing bound. -/
theorem public_seed_leftover_hashing [Nonempty K]
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC E) (σ : HermitianTC E) (a : ℝ)
    (hω : ∀ z, Positive (ω z)) (hσ : Positive σ) (hσtr : realTrace σ = 1)
    (ha : 0 ≤ a) (hdom : ∀ z, Positive (a • σ - ω z)) :
    (1 / 2 : ℝ) * ‖publicSeedState p h ω - publicSeedIdeal (K := K) p ω‖ ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * a * ∑ z, realTrace (ω z)) := by
  rw [← secrecyDefect_eq_publicSeed p hp h ω]
  exact leftover_hashing p hp h hh ω σ a hω hσ hσtr ha hdom

end CVQKD.Parallel.Extraction
