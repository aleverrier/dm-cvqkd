import QuantumInfo.ForMathlib.HermitianMat.Proj
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-!
Finite-dimensional defect estimate for domination transfer. This module imports
Physlib's spectral calculus, positive/negative parts and unhalved matrix trace
norm. No normalisation, invertibility or commutativity assumptions are used.
-/

open scoped RealInnerProductSpace

namespace CVQKD.Finite

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The nonnegative spectral projection realises the positive-part trace. -/
theorem inner_nonnegProjection_eq_trace_posPart (A : HermitianMat n ℂ) :
    ⟪HermitianMat.projLE 0 A, A⟫ = A⁺.trace := by
  have hmul : (HermitianMat.projLE 0 A).mat * A.mat = A⁺.mat := by
    rw [HermitianMat.projLE_zero_cfc]
    calc
      (A.cfc (fun x => if 0 ≤ x then 1 else 0)).mat * A.mat =
          (A.cfc (fun x => if 0 ≤ x then 1 else 0)).mat * (A.cfc id).mat := by
        rw [HermitianMat.cfc_id]
      _ = (A.cfc (fun x => (if 0 ≤ x then 1 else 0) * x)).mat := by
        rw [← HermitianMat.mat_cfc_mul]
        rfl
      _ = A⁺.mat := by
        rw [HermitianMat.posPart_eq_cfc_ite]
        congr 2
        funext x
        split_ifs <;> simp_all
  rw [HermitianMat.inner_eq_re_trace, hmul, HermitianMat.trace_eq_re_trace]

/-- Effects bound the trace pairing by the trace of the positive part. -/
theorem effect_inner_le_trace_posPart (E A : HermitianMat n ℂ)
    (hE : 0 ≤ E) (hE1 : E ≤ 1) : ⟪E, A⟫ ≤ A⁺.trace := by
  calc
    ⟪E, A⟫ ≤ ⟪E, A⁺⟫ := HermitianMat.inner_mono hE (HermitianMat.posPart_le A)
    _ ≤ ⟪1, A⁺⟫ := HermitianMat.inner_mono' (HermitianMat.posPart_nonneg A) hE1
    _ = A⁺.trace := HermitianMat.one_inner _

/-- Positive-part trace is monotone in Loewner order, though positive part itself is not. -/
theorem trace_posPart_mono {A B : HermitianMat n ℂ} (hAB : A ≤ B) :
    A⁺.trace ≤ B⁺.trace := by
  rw [← inner_nonnegProjection_eq_trace_posPart A]
  exact (HermitianMat.inner_mono (HermitianMat.projLE_nonneg 0 A) hAB).trans
    (effect_inner_le_trace_posPart _ _ (HermitianMat.projLE_nonneg 0 A)
      (HermitianMat.projLE_le_one 0 A))

/-- Positive-part trace is at most the unhalved matrix trace norm. -/
theorem trace_posPart_le_traceNorm (A : HermitianMat n ℂ) :
    A⁺.trace ≤ A.mat.traceNorm := by
  rw [HermitianMat.posPart_eq_cfc_max, HermitianMat.trace_cfc_eq,
    Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H]
  exact Finset.sum_le_sum fun i _ => max_le (le_abs_self _) (abs_nonneg _)

/-- Spectral positive/negative decomposition uses the unhalved trace norm. -/
theorem traceNorm_eq_trace_posPart_add_trace_negPart (A : HermitianMat n ℂ) :
    A.mat.traceNorm = A⁺.trace + A⁻.trace := by
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H,
    HermitianMat.posPart_eq_cfc_max, HermitianMat.negPart_eq_cfc_min,
    HermitianMat.trace_cfc_eq, HermitianMat.trace_cfc_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change |A.H.eigenvalues i| = max (A.H.eigenvalues i) 0 + max (-(A.H.eigenvalues i)) 0
  by_cases hi : 0 ≤ A.H.eigenvalues i
  · simp [abs_of_nonneg hi, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
  · have hi' := le_of_lt (lt_of_not_ge hi)
    simp [abs_of_nonpos hi', max_eq_right hi', max_eq_left (neg_nonneg.mpr hi')]

/-- The defect estimate uses arbitrary Hermitian reference operators, with no trace
normalisation or invertibility assumption. The application's PSD assumptions remain
on its external statement. -/
theorem defect_trace_le (w θ θtilde B : HermitianMat n ℂ) (c δ : ℝ)
    (hc : 0 ≤ c) (hwθ : w ≤ c • θ) (hθtildeB : θtilde ≤ B)
    (hδ : (θ - θtilde).mat.traceNorm ≤ δ) :
    (w - c • B)⁺.trace ≤ c * δ := by
  let E := HermitianMat.projLE 0 (w - c • B)
  have hE : 0 ≤ E := HermitianMat.projLE_nonneg _ _
  have hE1 : E ≤ 1 := HermitianMat.projLE_le_one _ _
  have horder : w - c • B ≤ c • (θ - θtilde) := by
    rw [smul_sub]
    exact sub_le_sub hwθ (smul_le_smul_of_nonneg_left hθtildeB hc)
  calc
    (w - c • B)⁺.trace = ⟪E, w - c • B⟫ :=
      (inner_nonnegProjection_eq_trace_posPart _).symm
    _ ≤ ⟪E, c • (θ - θtilde)⟫ := HermitianMat.inner_mono hE horder
    _ = c * ⟪E, θ - θtilde⟫ := HermitianMat.inner_smul_right _ _ _
    _ ≤ c * (θ - θtilde)⁺.trace :=
      mul_le_mul_of_nonneg_left (effect_inner_le_trace_posPart _ _ hE hE1) hc
    _ ≤ c * (θ - θtilde).mat.traceNorm :=
      mul_le_mul_of_nonneg_left (trace_posPart_le_traceNorm _) hc
    _ ≤ c * δ := mul_le_mul_of_nonneg_left hδ hc

/-- Adding the positive defect to the intended bound dominates both operators. -/
theorem defect_envelope_dominates (w D : HermitianMat n ℂ) :
    w ≤ D + (w - D)⁺ ∧ D ≤ D + (w - D)⁺ := by
  constructor
  · have h := HermitianMat.posPart_le (w - D)
    exact (sub_le_iff_le_add.mp h).trans_eq (add_comm _ _)
  · exact le_add_of_nonneg_right (HermitianMat.posPart_nonneg _)

open scoped MatrixOrder in
/-- Unbundled matrix form of the defect estimate, using Mathlib's CFC positive part. -/
theorem matrix_defect_trace_le (w θ θtilde B : Matrix n n ℂ) (c δ : ℝ)
    (hw : w.IsHermitian) (hθ : θ.IsHermitian) (hθtilde : θtilde.IsHermitian)
    (hB : B.IsHermitian) (hc : 0 ≤ c)
    (hwθ : w ≤ c • θ) (hθtildeB : θtilde ≤ B)
    (hδ : (θ - θtilde).traceNorm ≤ δ) :
    (Matrix.trace (w - c • B)⁺).re ≤ c * δ := by
  let wH : HermitianMat n ℂ := ⟨w, hw⟩
  let θH : HermitianMat n ℂ := ⟨θ, hθ⟩
  let θtildeH : HermitianMat n ℂ := ⟨θtilde, hθtilde⟩
  let BH : HermitianMat n ℂ := ⟨B, hB⟩
  have h := defect_trace_le wH θH θtildeH BH c δ hc hwθ hθtildeB hδ
  have hpart : ((wH - c • BH)⁺).mat = (w - c • B)⁺ :=
    HermitianMat.posPart_eq_posPart_toMat _
  change ((wH - c • BH)⁺).mat.trace.re ≤ c * δ at h
  rw [hpart] at h
  exact h

end CVQKD.Finite
