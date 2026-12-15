import CVQKD.TraceClass.TraceNormSandwich
import CVQKD.TraceClass.TraceNormSandwichContinuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Homogeneous rank-one disturbance in the genuine, unhalved Hermitian
trace norm. The Hilbert space is arbitrary and complete. No bound on the
norm of the input vector, finite-dimensional reduction, or commutation of
independent filters is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace NormedSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real polarization of rank-one Hermitian operators. -/
def vectorCross (a b : H) : HermitianTC H :=
  (1 / 2 : ℝ) • (rankOneHermitian (a + b) - rankOneHermitian (a - b))

theorem vectorCross_operator (a b : H) :
    operator (vectorCross a b) = rankOne ℂ a b + rankOne ℂ b a := by
  ext x
  simp only [vectorCross, map_smul, map_sub, rankOneHermitian_operator,
    smul_apply, sub_apply, add_apply, rankOne_apply, inner_add_left]
  module

def vectorCrossBilin : H →ₗ[ℝ] H →ₗ[ℝ] HermitianTC H :=
  LinearMap.mk₂ ℝ vectorCross
    (by
      intro a b c
      apply operator_injective
      ext x
      simp only [vectorCross_operator, map_add, add_apply, rankOne_apply]
      module)
    (by
      intro c a b
      apply operator_injective
      ext x
      simp only [vectorCross_operator, map_smul, smul_apply, add_apply,
        rankOne_apply, inner_smul_left_eq_smul]
      match_scalars <;> (try simp only [Algebra.smul_def]) <;> ring)
    (by
      intro a b c
      apply operator_injective
      ext x
      simp only [vectorCross_operator, map_add, add_apply, rankOne_apply]
      module)
    (by
      intro c a b
      apply operator_injective
      ext x
      simp only [vectorCross_operator, map_smul, smul_apply, add_apply,
        rankOne_apply, inner_smul_left_eq_smul]
      match_scalars <;> (try simp only [Algebra.smul_def]) <;> ring)

@[simp] theorem vectorCrossBilin_apply (a b : H) : vectorCrossBilin a b = vectorCross a b := rfl

theorem vectorCross_norm_le_square (a b : H) :
    ‖vectorCross a b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := norm_sub_le (rankOneHermitian (a + b)) (rankOneHermitian (a - b))
  simp only [rankOneHermitian_norm] at h
  rw [vectorCross, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [parallelogram_law_with_norm ℂ a b]

/-- The sharp product bound follows by normalizing two auxiliary vectors;
this does not normalize the density or impose a local mass bound. -/
theorem vectorCross_norm_le (a b : H) :
    ‖vectorCross a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  let B := vectorCrossBilin (H := H)
  change ‖B a b‖ ≤ _
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hu := vectorCross_norm_le_square (normalize a) (normalize b)
  rw [norm_normalize ha, norm_normalize hb] at hu
  have heq : B a b = ‖a‖ • ‖b‖ • B (normalize a) (normalize b) := by
    conv_lhs => rw [← norm_smul_normalize a, ← norm_smul_normalize b]
    simp only [map_smul, LinearMap.smul_apply]
    exact smul_comm _ _ _
  rw [heq, norm_smul, norm_smul, norm_norm, norm_norm]
  have h := mul_le_mul_of_nonneg_left hu (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  dsimp [B] at *
  nlinarith

/-- Rank-one difference estimate in the actual trace norm. -/
theorem rankOne_sub_norm_le_product (v w : H) :
    ‖rankOneHermitian v - rankOneHermitian w‖ ≤ ‖v - w‖ * ‖v + w‖ := by
  have heq : rankOneHermitian v - rankOneHermitian w =
      (1 / 2 : ℝ) • vectorCross (v - w) (v + w) := by
    apply operator_injective
    ext x
    simp only [map_sub, map_smul, rankOneHermitian_operator, vectorCross_operator,
      sub_apply, add_apply, smul_apply, rankOne_apply, inner_add_left]
    module
  rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := vectorCross_norm_le (v - w) (v + w)
  nlinarith

theorem rankOne_sub_norm_le (v w : H) :
    ‖rankOneHermitian v - rankOneHermitian w‖ ≤ (‖v‖ + ‖w‖) * ‖v - w‖ := by
  calc
    _ ≤ ‖v - w‖ * ‖v + w‖ := rankOne_sub_norm_le_product v w
    _ ≤ ‖v - w‖ * (‖v‖ + ‖w‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le v w) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The vector defect of a positive contraction is controlled by lost mass. -/
theorem positiveContraction_vector_defect (A : H →L[ℂ] H)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (v : H) :
    ‖v - A v‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖A v‖ ^ 2 := by
  have hA := (nonneg_iff_isPositive A).mp hA0
  have hs : A ^ 2 ≤ A := by
    simpa using CStarAlgebra.pow_antitone hA0 hA1 (show 1 ≤ 2 by decide)
  have hp : (A - A ^ 2).IsPositive := (nonneg_iff_isPositive _).mp (sub_nonneg.mpr hs)
  have hi := hp.re_inner_nonneg_right v
  change 0 ≤ (inner ℂ v ((A - A ^ 2) v)).re at hi
  have he : (inner ℂ v ((A ^ 2) v)).re = ‖A v‖ ^ 2 := by
    change (inner ℂ v (A (A v))).re = _
    calc
      _ = (inner ℂ v (A.adjoint (A v))).re := by rw [hA.isSymmetric.clm_adjoint_eq]
      _ = _ := by
        rw [adjoint_inner_right]
        exact (norm_sq_eq_re_inner (𝕜 := ℂ) (A v)).symm
  simp only [sub_apply, inner_sub_right, Complex.sub_re, he] at hi
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖v‖ ^ 2 - 2 * (inner ℂ v (A v)).re + ‖A v‖ ^ 2 ≤ _
  linarith

/-- Homogeneous gentle estimate. In particular, no pointwise assumption
`‖v‖ ≤ 1` is present, and the trace norm is unhalved. -/
theorem rankOne_positiveContraction_gentle (A : H →L[ℂ] H)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (v : H) :
    ‖rankOneHermitian v - rankOneHermitian (A v)‖ ≤
      2 * Real.sqrt (‖v‖ ^ 2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2)) := by
  have hn : ‖A‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg A hA0).mpr hA1
  have hv : ‖A v‖ ≤ ‖v‖ := by
    exact (A.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg v))
  have hd := positiveContraction_vector_defect A hA0 hA1 v
  have he : 0 ≤ ‖v‖ ^ 2 - ‖A v‖ ^ 2 := le_trans (sq_nonneg _) hd
  have hs : ‖v - A v‖ ≤ Real.sqrt (‖v‖ ^ 2 - ‖A v‖ ^ 2) :=
    (Real.le_sqrt (norm_nonneg _) he).mpr hd
  calc
    _ ≤ (‖v‖ + ‖A v‖) * ‖v - A v‖ := rankOne_sub_norm_le v (A v)
    _ ≤ (2 * ‖v‖) * Real.sqrt (‖v‖ ^ 2 - ‖A v‖ ^ 2) :=
      mul_le_mul (by linarith) hs (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]; ring

end CVQKD.Parallel.ClippingAssembly
