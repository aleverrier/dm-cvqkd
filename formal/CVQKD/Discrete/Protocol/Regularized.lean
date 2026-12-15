import CVQKD.Discrete.Protocol.Sylvester
import Mathlib.Topology.MetricSpace.Contracting

/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
namespace CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal


def gapOp (S : H →L[ℂ] H) := ‖S‖ • (1 : H →L[ℂ] H) - S

theorem gapOp_norm {S : H →L[ℂ] H} (hS : S.IsPositive) : ‖gapOp S‖ ≤ ‖S‖ := by
  have hp := (nonneg_iff_isPositive _).mpr hS
  have ha : S ≤ ‖S‖ • (1 : H →L[ℂ] H) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact hS.isSelfAdjoint.le_algebraMap_norm_self
  rw [gapOp,CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg S) (sub_nonneg.mpr ha),
    Algebra.algebraMap_eq_smul_one]
  exact sub_le_self _ hp

def update (S : H →L[ℂ] H) (A : G →L[ℂ] H) (δ : ℝ) (V : H →L[ℂ] G) : H →L[ℂ] G :=
  let T := (adjoint A).comp A
  (‖T‖ + ‖S‖ + δ)⁻¹ • ((gapOp T).comp V + V.comp (gapOp S) + (adjoint A).comp S)

theorem update_contraction {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)
    {δ : ℝ} (hδ : 0 < δ) :
    ContractingWith ((‖(adjoint A).comp A‖ + ‖S‖) /
      (‖(adjoint A).comp A‖ + ‖S‖ + δ)).toNNReal (update S A δ) := by
  let T := (adjoint A).comp A
  let p := ‖T‖ + ‖S‖
  have hp : 0 ≤ p := by unfold p; positivity
  have hpos : 0 < p + δ := by positivity
  refine ⟨?_,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · change (p/(p+δ)).toNNReal < 1
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
    exact (div_lt_one hpos).mpr (by linarith)
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
  have he : update S A δ x - update S A δ y =
      (p+δ)⁻¹ • ((gapOp T).comp (x-y) + (x-y).comp (gapOp S)) := by
    unfold update
    rw [← smul_sub,add_sub_add_right_eq_sub, comp_sub,sub_comp,add_sub_add_comm]
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hl := (opNorm_comp_le (gapOp T) (x-y)).trans
    (mul_le_mul_of_nonneg_right (gapOp_norm (isPositive_adjoint_comp_self A)) (norm_nonneg _))
  have hr := (opNorm_comp_le (x-y) (gapOp S)).trans
    (mul_le_mul_of_nonneg_left (gapOp_norm hS) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hl hr))
    (by positivity : 0 ≤ (p+δ)⁻¹)).trans_eq ?_
  unfold p T
  ring

def regularizedAdjoint {S : H →L[ℂ] H} (hS : S.IsPositive)
    (A : G →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :=
  ContractingWith.fixedPoint (update S A δ) (update_contraction hS A hδ)

theorem regularized_equation {S : H →L[ℂ] H} (hS : S.IsPositive)
    (A : G →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :
    FilterEquation S A (regularizedAdjoint hS A hδ) δ := by
  let V := regularizedAdjoint hS A hδ
  let T := (adjoint A).comp A
  have he : update S A δ V = V := (update_contraction hS A hδ).fixedPoint_isFixedPt
  have hd : ‖T‖ + ‖S‖ + δ ≠ 0 := by positivity
  have hf := congrArg (fun w : H →L[ℂ] G => (‖T‖ + ‖S‖ + δ) • w) he
  change (‖T‖ + ‖S‖ + δ) • ((‖T‖ + ‖S‖ + δ)⁻¹ • _) = _ at hf
  rw [smul_inv_smul₀ hd] at hf
  intro x
  have h := DFunLike.congr_fun hf x
  simp only [gapOp, T, add_apply, sub_apply,comp_apply,smul_apply,one_apply_eq_self,
    map_sub,map_smul_of_tower,add_smul] at h
  change V (S x) = adjoint A (S x - A (V x)) - δ • V x
  rw [map_sub]
  linear_combination (norm := abel) -h

theorem regularized_domination {S : H →L[ℂ] H} (hS : S.IsPositive)
    (A : G →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :
    let V := regularizedAdjoint hS A hδ
    (adjoint V).comp V ≤ (1/4:ℝ) • S :=
  filter_quarter S hS A _ hδ (regularized_equation hS A hδ)

end CVQKD.Discrete
