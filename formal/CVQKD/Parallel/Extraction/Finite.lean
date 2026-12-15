import CVQKD.Parallel.Extraction.Collision
import CVQKD.Parallel.Extraction.Whitening
import CVQKD.TraceClass.TraceNormFinite

/-! Exact finite-dimensional operator-domination leftover hashing.
The common positive bound is unnormalized and may be singular. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace CVQKD.Parallel.Extraction

variable {Z K F I : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K] [Fintype I] [DecidableEq I]

/-- Stronger finite matrix form: no normalization or mass cap is needed. -/
theorem matrix_leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (A : Z → HermitianMat I ℂ) (S : HermitianMat I ℂ)
    (hA : ∀ z, 0 ≤ A z) (hS : 0 ≤ S) (hAS : ∀ z, A z ≤ S) :
    (∑ f, p f * ∑ k, (hashDeviation (h f) A k).mat.traceNorm) ≤
      Real.sqrt ((Fintype.card K : ℝ) * S.trace * ∑ z, (A z).trace) := by
  classical
  choose B hB hBS hBA using fun z => exists_whitened_block (A z).mat S.mat (hA z) (hAS z)
  let R := fourthRoot S.mat
  let Φ := HermitianMat.conjLinear ℝ R
  have hR : R.conjTranspose = R := (fourthRoot_nonneg S.mat).isSelfAdjoint.star_eq
  have hΦ (z : Z) : Φ (B z) = A z := by
    apply HermitianMat.ext
    change R * (B z).mat * R.conjTranspose = (A z).mat
    rw [hR]
    exact hBA z
  have hrec (f : F) (k : K) : R * (hashDeviation (h f) B k).mat * R =
      (hashDeviation (h f) A k).mat := by
    have he : Φ (hashDeviation (h f) B k) = hashDeviation (h f) A k := by
      simp only [hashDeviation, map_sum, map_smul, hΦ]
    have hm := congrArg HermitianMat.mat he
    simpa only [Φ, HermitianMat.conjLinear_apply, HermitianMat.conj_apply_mat, hR] using hm
  let D := fun f k => (hashDeviation (h f) A k).mat.traceNorm
  let X := fun f k => hashDeviation (h f) B k
  have ht : 0 ≤ S.trace := HermitianMat.trace_nonneg hS
  have hd (f : F) (k : K) : D f k ^ 2 ≤ S.trace * ‖X f k‖ ^ 2 := by
    have hw := weighted_traceNorm_le S.mat hS (X f k)
    change (R * (X f k).mat * R).traceNorm ≤ Real.sqrt S.trace * ‖X f k‖ at hw
    rw [hrec] at hw
    calc
      _ ≤ (Real.sqrt S.trace * ‖X f k‖) ^ 2 :=
        pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) hw 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt ht]
  have hk (f : F) : (∑ k, D f k) ^ 2 ≤
      ((Fintype.card K : ℝ) * S.trace) * ∑ k, ‖X f k‖ ^ 2 := by
    calc
      _ ≤ (Fintype.card K : ℝ) * ∑ k, D f k ^ 2 := by
        simpa only [Finset.card_univ] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := D f))
      _ ≤ (Fintype.card K : ℝ) * ∑ k, S.trace * ‖X f k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hd f k)) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  have hc := collision_bound p hp h hh B (fun z z' => HermitianMat.inner_ge_zero (hB z) (hB z'))
  have hb (z : Z) : ‖B z‖ ^ 2 ≤ (A z).trace := by
    have he := whitened_collision_le S.mat (B z) (hB z) (hBS z)
    rw [hBA z] at he
    exact he
  have hcoef : 0 ≤ (Fintype.card K : ℝ) * S.trace := mul_nonneg (Nat.cast_nonneg _) ht
  apply Real.le_sqrt_of_sq_le
  change (∑ f, p f * ∑ k, D f k) ^ 2 ≤ _
  calc
    _ ≤ ∑ f, p f * (∑ k, D f k) ^ 2 := weighted_mean_sq_le p hp _
    _ ≤ ∑ f, p f * (((Fintype.card K : ℝ) * S.trace) * ∑ k, ‖X f k‖ ^ 2) :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hk f) (hp.1 f))
    _ = ((Fintype.card K : ℝ) * S.trace) * ∑ f, p f * ∑ k, ‖X f k‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ ≤ ((Fintype.card K : ℝ) * S.trace) * ∑ z, ‖B z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hc hcoef
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun z _ => hb z)) hcoef

open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

omit [Nonempty K] in
/-- Exact matrix-to-operator difference bridge; uses the actual retained marginal. -/
theorem ofMatrix_hashDeviation (g : Z → K) (A : Z → HermitianMat I ℂ) (k : K) :
    ofMatrix (hashDeviation g A k) =
      pushforward g (fun z => ofMatrix (A z)) k -
        (Fintype.card K : ℝ)⁻¹ • ∑ z, ofMatrix (A z) := by
  rw [hashDeviation_eq, map_sub, map_smul, map_sum]
  congr 1
  simp only [pushforward, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp

/-- Genuine Hermitian trace-norm finite endpoint, with an arbitrary common
positive bound S. Neither S nor the accepted state is renormalized. -/
theorem finite_leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC (EuclideanSpace ℂ I)) (S : HermitianTC (EuclideanSpace ℂ I))
    (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hdom : ∀ z, Positive (S - ω z)) :
    secrecyDefect p h ω ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z)) := by
  let A : Z → HermitianMat I ℂ := fun z => ⟨matrixOf (ω z), matrixOf_hermitian (ω z)⟩
  let SH : HermitianMat I ℂ := ⟨matrixOf S, matrixOf_hermitian S⟩
  have hA (z : Z) : 0 ≤ A z := HermitianMat.zero_le_iff.mpr (matrixOf_positive (hω z))
  have hSH : 0 ≤ SH := HermitianMat.zero_le_iff.mpr (matrixOf_positive hS)
  have hAS (z : Z) : A z ≤ SH := by
    have hd := matrixOf_positive (hdom z)
    rw [map_sub] at hd
    exact Matrix.le_iff.mpr hd
  have hm := matrix_leftover_hashing p hp h hh A SH hA hSH hAS
  have htrS : SH.trace = realTrace S := matrixOf_trace S
  have htr (z : Z) : (A z).trace = realTrace (ω z) := matrixOf_trace (ω z)
  rw [htrS] at hm
  simp only [htr] at hm
  have hback (z : Z) : ofMatrix (A z) = ω z := ofMatrix_matrixOf (ω z)
  have hn (f : F) (k : K) :
      ‖pushforward (h f) ω k - (Fintype.card K : ℝ)⁻¹ • ∑ z, ω z‖ =
        (hashDeviation (h f) A k).mat.traceNorm := by
    have he := ofMatrix_hashDeviation (h f) A k
    simp only [hback] at he
    rw [← he]
    exact ofMatrix_traceNorm _
  rw [secrecyDefect_eq]
  simp only [hn]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

end CVQKD.Parallel.Extraction
