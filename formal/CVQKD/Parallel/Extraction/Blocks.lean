import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite classical blocks, with the unhalved sum of genuine block norms.
The generic normed-space algebra will be instantiated with HermitianTC. -/
noncomputable section
open scoped BigOperators
namespace CVQKD.Parallel.Extraction

variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Probability weights of an independent public seed. -/
def ProbabilityWeights (p : F → ℝ) : Prop := (∀ f, 0 ≤ p f) ∧ ∑ f, p f = 1

/-- Collision probability, with no charge for the seed alphabet. -/
def TwoUniversal (p : F → ℝ) (h : F → Z → K) : Prop :=
  ∀ z z', z ≠ z' → (∑ f, p f * if h f z = h f z' then 1 else 0) ≤
    (Fintype.card K : ℝ)⁻¹

/-- Unhalved integrated norm for finite classical blocks. -/
def blockNorm (x : Z → V) : ℝ := ∑ z, ‖x z‖

/-- Deterministic classical postprocessing, preserving the quantum block. -/
def pushforward (h : Z → K) (x : Z → V) (k : K) : V :=
  ∑ z, if h z = k then x z else 0

/-- Replace only the key by a uniform key, retaining its actual marginal. -/
def uniformKey (x : K → V) (_k : K) : V :=
  (Fintype.card K : ℝ)⁻¹ • ∑ k, x k

def centered (x : K → V) (k : K) : V := x k - uniformKey x k

/-- Half trace distance from uniform key times the actual retained marginal. -/
def keyDefect (x : K → V) : ℝ := (1 / 2 : ℝ) * blockNorm (centered x)

/-- Actual public-seed secrecy distance after hashing. -/
def secrecyDefect (p : F → ℝ) (h : F → Z → K) (x : Z → V) : ℝ :=
  ∑ f, p f * keyDefect (pushforward (h f) x)

omit [NormedSpace ℝ V] in
@[simp] theorem sum_pushforward (h : Z → K) (x : Z → V) :
    ∑ k, pushforward h x k = ∑ z, x z := by
  classical
  simp only [pushforward]
  rw [Finset.sum_comm]
  simp

omit [Fintype K] [NormedSpace ℝ V] in
@[simp] theorem pushforward_sub (h : Z → K) (x y : Z → V) :
    pushforward h (fun z => x z - y z) = fun k => pushforward h x k - pushforward h y k := by
  funext k
  simp only [pushforward, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp

omit [DecidableEq K] in
@[simp] theorem uniformKey_sub (x y : K → V) :
    uniformKey (fun k => x k - y k) = fun k => uniformKey x k - uniformKey y k := by
  funext k
  simp only [uniformKey, Finset.sum_sub_distrib, smul_sub]

omit [DecidableEq K] in
@[simp] theorem centered_sub (x y : K → V) :
    centered (fun k => x k - y k) = fun k => centered x k - centered y k := by
  funext k
  simp only [centered, uniformKey_sub]
  abel

omit [NormedSpace ℝ V] in
theorem blockNorm_nonneg (x : Z → V) : 0 ≤ blockNorm x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [NormedSpace ℝ V] in
theorem blockNorm_add_le (x y : Z → V) :
    blockNorm (fun z => x z + y z) ≤ blockNorm x + blockNorm y := by
  simpa only [blockNorm, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun z _ => norm_add_le (x z) (y z))

omit [NormedSpace ℝ V] in
theorem blockNorm_sub_le (x y : Z → V) :
    blockNorm (fun z => x z - y z) ≤ blockNorm x + blockNorm y := by
  simpa only [blockNorm, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun z _ => norm_sub_le (x z) (y z))

omit [NormedSpace ℝ V] in
theorem blockNorm_le_insert (x y : Z → V) :
    blockNorm x ≤ blockNorm y + blockNorm (fun z => x z - y z) := by
  have h := blockNorm_add_le y (fun z => x z - y z)
  simpa only [add_sub_cancel] using h

omit [NormedSpace ℝ V] in
theorem pushforward_blockNorm_le (h : Z → K) (x : Z → V) :
    blockNorm (pushforward h x) ≤ blockNorm x := by
  calc
    _ ≤ ∑ k, ∑ z, ‖if h z = k then x z else 0‖ :=
      Finset.sum_le_sum (fun k _ => norm_sum_le _ _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [apply_ite norm, norm_zero]
      simp [blockNorm]

omit [DecidableEq K] in
theorem uniformKey_blockNorm [Nonempty K] (x : K → V) :
    blockNorm (uniformKey x) = ‖∑ k, x k‖ := by
  have hc : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [blockNorm, uniformKey, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

omit [DecidableEq K] in
theorem uniformKey_blockNorm_le [Nonempty K] (x : K → V) :
    blockNorm (uniformKey x) ≤ blockNorm x := by
  rw [uniformKey_blockNorm]
  exact norm_sum_le _ _

omit [DecidableEq K] in
theorem centered_blockNorm_le [Nonempty K] (x : K → V) :
    blockNorm (centered x) ≤ 2 * blockNorm x := by
  have h := blockNorm_sub_le x (uniformKey x)
  have hu := uniformKey_blockNorm_le x
  change blockNorm (centered x) ≤ _ at h
  linarith

omit [DecidableEq K] in
theorem keyDefect_nonneg (x : K → V) : 0 ≤ keyDefect x :=
  mul_nonneg (by norm_num) (blockNorm_nonneg _)

omit [DecidableEq K] in
/-- Both the real state and its ideal retained marginal change. -/
theorem keyDefect_approximation [Nonempty K] (x y : K → V) :
    keyDefect x ≤ keyDefect y + blockNorm (fun k => x k - y k) := by
  have h := blockNorm_le_insert (centered x) (centered y)
  rw [← centered_sub] at h
  have h' := centered_blockNorm_le (fun k => x k - y k)
  unfold keyDefect
  linarith

theorem secrecyDefect_nonneg (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (x : Z → V) : 0 ≤ secrecyDefect p h x :=
  Finset.sum_nonneg (fun f _ => mul_nonneg (hp.1 f) (keyDefect_nonneg _))

/-- Hash the same two inputs with the same independent seed; approximation
cost is the pre-hashing unhalved distance, with constant exactly one. -/
theorem secrecyDefect_approximation [Nonempty K] (p : F → ℝ)
    (hp : ProbabilityWeights p) (h : F → Z → K) (x y : Z → V) :
    secrecyDefect p h x ≤ secrecyDefect p h y + blockNorm (fun z => x z - y z) := by
  have hf (f : F) : keyDefect (pushforward (h f) x) ≤
      keyDefect (pushforward (h f) y) + blockNorm (fun z => x z - y z) := by
    have h₁ := keyDefect_approximation (pushforward (h f) x) (pushforward (h f) y)
    rw [← pushforward_sub] at h₁
    exact h₁.trans (add_le_add le_rfl (pushforward_blockNorm_le (h f) _))
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun f _ => mul_le_mul_of_nonneg_left (hf f) (hp.1 f))
  simpa only [secrecyDefect, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp.2, one_mul] using hs

/-- Expanded endpoint uses the original marginal sum_z x_z exactly. -/
theorem secrecyDefect_eq (p : F → ℝ) (h : F → Z → K) (x : Z → V) :
    secrecyDefect p h x = (1 / 2 : ℝ) * ∑ f, p f * ∑ k,
      ‖pushforward (h f) x k - (Fintype.card K : ℝ)⁻¹ • ∑ z, x z‖ := by
  simp only [secrecyDefect, keyDefect, blockNorm, centered, uniformKey, sum_pushforward]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

end CVQKD.Parallel.Extraction
