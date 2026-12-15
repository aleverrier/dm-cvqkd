import CVQKD.Finite.Ancilla
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Literal occupation-basis vectorization. These finite algebraic identities
do not identify a mixed invariant state with an invariant vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
namespace CVQKD.Purification
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Input/AB index first, canonical-copy index second. -/
def vec (C : Matrix I I ℂ) : EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 (fun ab => C ab.1 ab.2)

/-- Literal matrix of the unnormalised rank one of the vectorized matrix. -/
def vecRankOne (C : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  fun ab cd => C ab.1 ab.2 * conj (C cd.1 cd.2)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem vec_apply (C : Matrix I I ℂ) (a b : I) : vec C (a,b) = C a b := rfl

omit [DecidableEq I] in
theorem vecRankOne_posSemidef (C : Matrix I I ℂ) : (vecRankOne C).PosSemidef := by
  convert! Matrix.PosSemidef.outer_self_conj (fun ab : I × I => C ab.1 ab.2) using 1

omit [DecidableEq I] in
theorem vecRankOne_traceRight (C : Matrix I I ℂ) :
    (vecRankOne C).traceRight = C * Cᴴ := by
  ext a c
  simp [Matrix.traceRight, vecRankOne, Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [DecidableEq I] in
theorem vecRankOne_traceLeft (C : Matrix I I ℂ) :
    (vecRankOne C).traceLeft = (Cᴴ * C)ᵀ := by
  ext b d
  simp only [Matrix.traceLeft, vecRankOne, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [DecidableEq I] in
theorem vec_norm_sq (C : Matrix I I ℂ) : ‖vec C‖ ^ 2 = (C * Cᴴ).trace.re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Fintype.sum_prod_type, vec_apply, RCLike.star_def]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp [Complex.mul_conj, Complex.sq_norm]

omit [DecidableEq I] in
/-- The conjugations follow from the literal coefficients and hold for every
matrix W, without any invertibility assumption. -/
theorem vec_covariance (W C : Matrix I I ℂ) :
    (W ⊗ₖ W.map (starRingEnd ℂ)) *ᵥ (vec C : I × I → ℂ) =
      (vec (W * C * Wᴴ) : I × I → ℂ) := by
  funext ab
  rcases ab with ⟨a,b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.map_apply, vec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The unique positive square root, including the zero and singular cases. -/
def canonicalMatrix (r : Matrix I I ℂ) : Matrix I I ℂ := CFC.sqrt r

theorem canonicalMatrix_posSemidef (r : Matrix I I ℂ) :
    (canonicalMatrix r).PosSemidef := (CFC.sqrt_nonneg r).posSemidef

theorem canonicalMatrix_sq {r : Matrix I I ℂ} (hr : r.PosSemidef) :
    canonicalMatrix r * canonicalMatrix r = r := by
  exact CFC.sqrt_mul_sqrt_self r hr.nonneg

theorem canonical_marginals {r : Matrix I I ℂ} (hr : r.PosSemidef) :
    (vecRankOne (canonicalMatrix r)).traceRight = r ∧
    (vecRankOne (canonicalMatrix r)).traceLeft = rᵀ := by
  have hstar := (canonicalMatrix_posSemidef r).isHermitian.eq
  constructor
  · rw [vecRankOne_traceRight, hstar, canonicalMatrix_sq hr]
  · rw [vecRankOne_traceLeft, hstar, canonicalMatrix_sq hr]

theorem canonical_norm_sq {r : Matrix I I ℂ} (hr : r.PosSemidef) :
    ‖vec (canonicalMatrix r)‖ ^ 2 = r.trace.re := by
  rw [vec_norm_sq, (canonicalMatrix_posSemidef r).isHermitian.eq,
    canonicalMatrix_sq hr]

theorem canonicalMatrix_unitary_invariant {r : Matrix I I ℂ} (hr : r.PosSemidef)
    (W : Matrix.unitaryGroup I ℂ) (hW : W.val * r * W.valᴴ = r) :
    W.val * canonicalMatrix r * W.valᴴ = canonicalMatrix r := by
  have hpos : (W.val * canonicalMatrix r * W.valᴴ).PosSemidef :=
    (canonicalMatrix_posSemidef r).mul_mul_conjTranspose_same W.val
  have hWW : W.valᴴ * W.val = 1 := W.property.1
  have hs : (W.val * canonicalMatrix r * W.valᴴ) *
      (W.val * canonicalMatrix r * W.valᴴ) = r := by
    calc
      _ = W.val * (canonicalMatrix r * canonicalMatrix r) * W.valᴴ := by
        calc
          _ = W.val * canonicalMatrix r * (W.valᴴ * W.val) *
              canonicalMatrix r * W.valᴴ := by noncomm_ring
          _ = _ := by rw [hWW]; simp only [Matrix.mul_one];
                      noncomm_ring
      _ = r := by rw [canonicalMatrix_sq hr, hW]
  exact (CFC.sqrt_eq_iff _ _ hr.nonneg hpos.nonneg).mpr hs |>.symm

end CVQKD.Purification
