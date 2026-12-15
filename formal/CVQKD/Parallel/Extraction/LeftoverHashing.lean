import CVQKD.Parallel.Extraction.Finite
import CVQKD.Parallel.Extraction.Compression

/-! Operator-domination leftover hashing for arbitrary complete complex Hilbert
spaces. No rank restriction, support inverse or trace-class completeness occurs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Arbitrary-Eve finite-to-infinite theorem with an unnormalized common
positive bound. This stronger form removes compressed-reference normalization. -/
theorem operator_leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC E) (S : HermitianTC E)
    (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hdom : ∀ z, Positive (S - ω z)) :
    secrecyDefect p h ω ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z)) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, U, hU⟩ := exists_common_finiteCompression_blockNorm ω hε
  let C := sandwichMap U.toContinuousLinearMap.adjoint
  let J := sandwichMap U.toContinuousLinearMap
  let ωc := fun z => C (ω z)
  have hωc (z : Z) : Positive (ωc z) := sandwichMap_positive _ (hω z)
  have hSc : Positive (C S) := sandwichMap_positive _ hS
  have hdomc (z : Z) : Positive (C S - ωc z) := compression_domination U (hdom z)
  have hfin := finite_leftover_hashing p hp h hh ωc (C S) hωc hSc hdomc
  have htr : realTrace (C S) ≤ realTrace S := compression_trace_le U hS
  have hm : (∑ z, realTrace (ωc z)) ≤ ∑ z, realTrace (ω z) :=
    Finset.sum_le_sum (fun z _ => compression_trace_le U (hω z))
  have harg : (Fintype.card K : ℝ) * realTrace (C S) * ∑ z, realTrace (ωc z) ≤
      (Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z) :=
    mul_le_mul (mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)) hm
      (Finset.sum_nonneg (fun z _ => (hωc z).trace_nonneg))
      (mul_nonneg (Nat.cast_nonneg _) hS.trace_nonneg)
  have hbound := hfin.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) (by norm_num))
  have he : secrecyDefect p h (fun z => J (ωc z)) = secrecyDefect p h ωc :=
    secrecyDefect_isometry J (sandwichMap_isometry_norm U) p h ωc
  have ha := secrecyDefect_approximation p hp h ω (fun z => J (ωc z))
  rw [he] at ha
  change blockNorm (fun z => ω z - J (ωc z)) < ε at hU
  linarith

/-- Exact unsmoothed operator-domination leftover-hashing bound. The reference
is normalized, while the ideal comparison uses the actual marginal of ω.
The tight mass-dependent bound even holds without a mass cap. -/
theorem leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC E) (σ : HermitianTC E) (a : ℝ)
    (hω : ∀ z, Positive (ω z)) (hσ : Positive σ) (hσtr : realTrace σ = 1)
    (ha : 0 ≤ a) (hdom : ∀ z, Positive (a • σ - ω z)) :
    secrecyDefect p h ω ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * a * ∑ z, realTrace (ω z)) := by
  have hmain := operator_leftover_hashing p hp h hh ω (a • σ) hω (hσ.smul ha) hdom
  simpa only [map_smul, smul_eq_mul, hσtr, mul_one] using hmain

/-- The requested subnormalized endpoint and its mass-free relaxation. -/
theorem leftover_hashing_subnormalized (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC E) (σ : HermitianTC E) (a : ℝ)
    (hω : ∀ z, Positive (ω z)) (hσ : Positive σ) (hσtr : realTrace σ = 1)
    (ha : 0 ≤ a) (hdom : ∀ z, Positive (a • σ - ω z))
    (hmass : (∑ z, realTrace (ω z)) ≤ 1) :
    secrecyDefect p h ω ≤
        (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * a * ∑ z, realTrace (ω z)) ∧
      secrecyDefect p h ω ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * a) := by
  have hmain := leftover_hashing p hp h hh ω σ a hω hσ hσtr ha hdom
  refine ⟨hmain, hmain.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hmass (mul_nonneg (Nat.cast_nonneg _) ha)

end CVQKD.Parallel.Extraction
