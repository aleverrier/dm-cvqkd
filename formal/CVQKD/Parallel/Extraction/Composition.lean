import CVQKD.Parallel.Extraction.LeftoverHashing
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Approximation, removed-positive-branch cost, and conditional extraction.
No statement here establishes the pre-hashing premises for reconciliation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A positive finite-classical branch has norm equal to its actual mass. -/
theorem positive_blockNorm_eq_trace (ω : Z → HermitianTC E) (hω : ∀ z, Positive (ω z)) :
    blockNorm ω = ∑ z, realTrace (ω z) := by
  unfold blockNorm
  apply Finset.sum_congr rfl
  intro z _
  exact (hω z).traceNorm_eq

/-- Unhalved approximation at the pre-hashing input costs d in secrecy. -/
theorem approximation_cost (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K)
    (ω W : Z → HermitianTC E) (d : ℝ)
    (hd : blockNorm (fun z => ω z - W z) ≤ d) :
    secrecyDefect p h ω ≤ secrecyDefect p h W + d :=
  (secrecyDefect_approximation p hp h ω W).trans (add_le_add le_rfl hd)

/-- Removing a positive accepted branch costs at most its unnormalized mass. -/
theorem removed_branch_cost (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K)
    (ω good : Z → HermitianTC E) (εbad : ℝ)
    (hbad : ∀ z, Positive (ω z - good z))
    (hmass : (∑ z, realTrace (ω z - good z)) ≤ εbad) :
    secrecyDefect p h ω ≤ secrecyDefect p h good + εbad := by
  apply approximation_cost p hp h ω good εbad
  rw [positive_blockNorm_eq_trace _ hbad]
  exact hmass

/-- Conditional extraction from an explicit pre-hashing GOOD-branch witness.
The witness, approximation, and bad-branch premises are not derived here. -/
theorem conditional_extraction (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h) (ell : ℕ)
    (hcard : Fintype.card K = 2 ^ ell)
    (ω good W : Z → HermitianTC E) (σ : HermitianTC E) (a1 d εbad : ℝ)
    (hW : ∀ z, Positive (W z)) (hσ : Positive σ) (hσtr : realTrace σ = 1)
    (ha1 : 0 ≤ a1) (hdom : ∀ z, Positive (a1 • σ - W z))
    (hWmass : (∑ z, realTrace (W z)) ≤ 1)
    (hd : blockNorm (fun z => good z - W z) ≤ d)
    (hbad : ∀ z, Positive (ω z - good z))
    (hbadmass : (∑ z, realTrace (ω z - good z)) ≤ εbad) :
    secrecyDefect p h ω ≤ d + εbad + (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * a1) := by
  have hlhl := (leftover_hashing_subnormalized p hp h hh W σ a1 hW hσ hσtr ha1 hdom hWmass).2
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hlhl
  have happ := approximation_cost p hp h good W d hd
  have hremove := removed_branch_cost p hp h ω good εbad hbad hbadmass
  linarith

/-- The stated logarithmic key-length condition implies the exact squared
privacy-amplification inequality with a1=A*2^(m+r_ver)/L. -/
theorem key_length_power_bound (ell m rver : ℕ) (A L εPA : ℝ)
    (hA : 0 < A) (hL : 0 < L) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ Real.logb 2 L - Real.logb 2 A - (m : ℝ) - (rver : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (2 : ℝ) ^ ell * (A * (2 : ℝ) ^ (m + rver) / L) ≤ εPA ^ 2 := by
  have hlog : Real.logb 2 ((2 : ℝ) ^ ell * (A * (2 : ℝ) ^ (m + rver) / L)) =
      (ell : ℝ) + Real.logb 2 A + (m : ℝ) + (rver : ℝ) - Real.logb 2 L := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_div (by positivity) hL.ne', Real.logb_mul hA.ne' (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  have hinv : Real.logb 2 (1 / εPA) = -Real.logb 2 εPA := by
    rw [one_div, Real.logb_inv]
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [hlog, Real.logb_pow]
  rw [hinv] at hlen
  norm_num
  linarith

/-- The literal key condition gives εPA/2, before the manuscript relaxes it. -/
theorem key_length_pa_bound (ell m rver : ℕ) (A L εPA : ℝ)
    (hA : 0 < A) (hL : 0 < L) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ Real.logb 2 L - Real.logb 2 A - (m : ℝ) - (rver : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * (A * (2 : ℝ) ^ (m + rver) / L)) ≤ εPA / 2 := by
  have hs := Real.sqrt_le_sqrt (key_length_power_bound ell m rver A L εPA hA hL hε hlen)
  rw [Real.sqrt_sq hε.le] at hs
  linarith

/-- Conditional extraction with the manuscript's relaxed εPA term. -/
theorem conditional_extraction_key_length (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h) (ell m rver : ℕ)
    (hcard : Fintype.card K = 2 ^ ell)
    (ω good W : Z → HermitianTC E) (σ : HermitianTC E) (A L d εbad εPA : ℝ)
    (hA : 0 < A) (hL : 0 < L) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ Real.logb 2 L - Real.logb 2 A - (m : ℝ) - (rver : ℝ) -
      2 * Real.logb 2 (1 / εPA))
    (hW : ∀ z, Positive (W z)) (hσ : Positive σ) (hσtr : realTrace σ = 1)
    (hdom : ∀ z, Positive ((A * (2 : ℝ) ^ (m + rver) / L) • σ - W z))
    (hWmass : (∑ z, realTrace (W z)) ≤ 1)
    (hd : blockNorm (fun z => good z - W z) ≤ d)
    (hbad : ∀ z, Positive (ω z - good z))
    (hbadmass : (∑ z, realTrace (ω z - good z)) ≤ εbad) :
    secrecyDefect p h ω ≤ d + εbad + εPA / 2 ∧
      secrecyDefect p h ω ≤ d + εbad + εPA := by
  have he := conditional_extraction p hp h hh ell hcard ω good W σ
    (A * (2 : ℝ) ^ (m + rver) / L) d εbad hW hσ hσtr (by positivity) hdom hWmass hd hbad hbadmass
  have hpa := key_length_pa_bound ell m rver A L εPA hA hL hε hlen
  constructor <;> linarith

/-- Exact scalar specialization to v0.5: L=2^(2n), A=c_dF*2^b0.
This proves no optical, parameter-estimation, or reconciliation premise. -/
theorem manuscript_key_length_pa_bound (ell n m rver : ℕ) (cdf b0 εPA : ℝ)
    (hcdf : 0 < cdf) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b0 - Real.logb 2 cdf - (m : ℝ) - (rver : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell *
      ((cdf * (2 : ℝ) ^ b0) * (2 : ℝ) ^ (m + rver) / (2 : ℝ) ^ (2 * n))) ≤ εPA / 2 := by
  apply key_length_pa_bound ell m rver (cdf * (2 : ℝ) ^ b0) ((2 : ℝ) ^ (2 * n)) εPA
    (by positivity) (by positivity) hε
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    Real.logb_mul hcdf.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
  push_cast
  linarith

end CVQKD.Parallel.Extraction
