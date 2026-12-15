import CVQKD.Finite.NormBridges
import CVQKD.Finite.Contraction

/-! Finite singularity-safe whitening and the weighted Schatten estimate.
There are no inverses in this construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace CVQKD.Parallel.Extraction

variable {I : Type*} [Fintype I] [DecidableEq I]

def fourthRoot (S : Matrix I I ℂ) : Matrix I I ℂ := CFC.sqrt (CFC.sqrt S)

theorem fourthRoot_nonneg (S : Matrix I I ℂ) : 0 ≤ fourthRoot S := CFC.sqrt_nonneg _

theorem fourthRoot_sq (S : Matrix I I ℂ) :
    fourthRoot S * fourthRoot S = CFC.sqrt S :=
  CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg S)

theorem fourthRoot_four {S : Matrix I I ℂ} (hS : 0 ≤ S) : fourthRoot S ^ 4 = S := by
  calc
    _ = (fourthRoot S * fourthRoot S) * (fourthRoot S * fourthRoot S) := by noncomm_ring
    _ = S := by rw [fourthRoot_sq, CFC.sqrt_mul_sqrt_self S hS]

/-- Every dominated block has a PSD whitened representative even when S is singular. -/
theorem exists_whitened_block (A S : Matrix I I ℂ) (hA : 0 ≤ A) (hAS : A ≤ S) :
    ∃ B : HermitianMat I ℂ, 0 ≤ B ∧ B.mat ≤ CFC.sqrt S ∧
      fourthRoot S * B.mat * fourthRoot S = A := by
  obtain ⟨L, hL, hfac⟩ := CVQKD.exists_sqrt_contraction A S hA hAS
  let R := fourthRoot S
  have hR : 0 ≤ R := fourthRoot_nonneg S
  have hRstar : star R = R := hR.isSelfAdjoint.star_eq
  have hC : 0 ≤ star L * L := star_mul_self_nonneg L
  have hB : 0 ≤ R * (star L * L) * R := by
    simpa only [hRstar] using star_left_conjugate_nonneg hC R
  let B : HermitianMat I ℂ := ⟨R * (star L * L) * R, hB.isSelfAdjoint⟩
  refine ⟨B, hB, ?_, ?_⟩
  · have hm := star_left_conjugate_le_conjugate hL R
    change R * (star L * L) * R ≤ CFC.sqrt S
    calc
      _ ≤ R * R := by simpa only [hRstar, mul_one] using hm
      _ = _ := fourthRoot_sq S
  · have hfacstar := congrArg star hfac
    rw [star_mul, (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq] at hfacstar
    change R * (R * (star L * L) * R) * R = A
    calc
      _ = (R * R) * (star L * L) * (R * R) := by noncomm_ring
      _ = (CFC.sqrt S * star L) * (L * CFC.sqrt S) := by
        change (fourthRoot S * fourthRoot S) * _ * (fourthRoot S * fourthRoot S) = _
        rw [fourthRoot_sq]
        noncomm_ring
      _ = A := by rw [hfacstar, hfac, CFC.sqrt_mul_sqrt_self A hA]

/-- Exact Schatten-4 square, including zero and singular matrices. -/
theorem schatten_four_sq (R : Matrix I I ℂ) (hR : 0 ≤ R) :
    schattenNorm R 4 ^ (2 : ℕ) = Real.sqrt (R ^ (4 : ℕ)).trace.re := by
  let RH : HermitianMat I ℂ := ⟨R, hR.isSelfAdjoint⟩
  have hRH : 0 ≤ RH := hR
  have he : (RH ^ (4 : ℝ)).mat = R ^ (4 : ℕ) := by
    simp only [HermitianMat.rpow_eq_cfc, Real.rpow_ofNat,
      HermitianMat.cfc_pow, HermitianMat.mat_pow]
    rfl
  have hp := trace_eq_schattenNorm_rpow RH hRH 4 (by norm_num)
  rw [HermitianMat.trace_eq_re_trace, he] at hp
  change (R ^ (4 : ℕ)).trace.re = schattenNorm R 4 ^ (4 : ℝ) at hp
  have hp' : schattenNorm R 4 ^ (4 : ℕ) = (R ^ (4 : ℕ)).trace.re := by
    simpa only [Real.rpow_ofNat] using hp.symm
  have ht : 0 ≤ (R ^ (4 : ℕ)).trace.re := by rw [← hp']; positivity
  have hs := Real.sq_sqrt ht
  have hn := Real.sqrt_nonneg (R ^ (4 : ℕ)).trace.re
  apply (sq_eq_sq₀ (sq_nonneg (schattenNorm R 4)) hn).mp
  calc
    (schattenNorm R 4 ^ (2 : ℕ)) ^ (2 : ℕ) = schattenNorm R 4 ^ (4 : ℕ) := by ring
    _ = _ := hp'.trans hs.symm

/-- The actual trace norm is bounded using Schatten Holder (4,2,4).
The intermediate Hilbert-Schmidt norm is not the final norm. -/
theorem weighted_traceNorm_le (S : Matrix I I ℂ) (hS : 0 ≤ S) (X : HermitianMat I ℂ) :
    (fourthRoot S * X.mat * fourthRoot S).traceNorm ≤
      Real.sqrt S.trace.re * ‖X‖ := by
  let R := fourthRoot S
  have h₁ := schattenNorm_mul_le R X.mat (r := 4 / 3) (p := 4) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := schattenNorm_mul_le (R * X.mat) R (r := 1) (p := 4 / 3) (q := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [CVQKD.Finite.schattenNorm_one_eq_traceNorm] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₁ (schattenNorm_nonneg R 4)
  have hsq : schattenNorm R 4 ^ (2 : ℕ) = Real.sqrt S.trace.re := by
    rw [schatten_four_sq R (fourthRoot_nonneg S)]
    change Real.sqrt (fourthRoot S ^ 4).trace.re = _
    rw [fourthRoot_four hS]
  have htwo : schattenNorm X.mat 2 = ‖X‖ := by
    rw [CVQKD.Finite.schattenNorm_two_eq_sqrt_trace, X.H.eq]
    exact (HermitianMat.norm_eq_sqrt_inner_self X).symm
  calc
    _ ≤ schattenNorm R 4 * schattenNorm X.mat 2 * schattenNorm R 4 := h₂.trans h₃
    _ = (schattenNorm R 4 ^ (2 : ℕ)) * schattenNorm X.mat 2 := by ring
    _ = _ := by rw [hsq, htwo]

/-- Domination of each whitened block controls its collision diagonal. -/
theorem whitened_collision_le (S : Matrix I I ℂ) (B : HermitianMat I ℂ)
    (hB : 0 ≤ B) (hBS : B.mat ≤ CFC.sqrt S) :
    ‖B‖ ^ 2 ≤ (fourthRoot S * B.mat * fourthRoot S).trace.re := by
  let Q : HermitianMat I ℂ := ⟨CFC.sqrt S, (CFC.sqrt_nonneg S).isSelfAdjoint⟩
  have hm := HermitianMat.inner_mono hB (show B ≤ Q from hBS)
  rw [real_inner_self_eq_norm_sq] at hm
  change ‖B‖ ^ 2 ≤ (B.mat * CFC.sqrt S).trace.re at hm
  have ht : (fourthRoot S * B.mat * fourthRoot S).trace =
      (B.mat * CFC.sqrt S).trace := by
    rw [Matrix.trace_mul_cycle, fourthRoot_sq, Matrix.trace_mul_comm]
  rw [ht]
  exact hm

end CVQKD.Parallel.Extraction
