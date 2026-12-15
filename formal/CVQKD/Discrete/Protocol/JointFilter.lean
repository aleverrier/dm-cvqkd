import CVQKD.Discrete.Protocol.Stability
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

open MeasureTheory Filter
open scoped Topology


def regScale (k : ℕ) : ℝ := 1 / ((k:ℝ) + 1)

theorem regScale_pos (k : ℕ) : 0 < regScale k := by unfold regScale; positivity

theorem regScale_zero : Tendsto regScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem regularized_limit : ∃ V, Tendsto
    (fun k => regularizedAdjoint hS A (regScale_pos k)) atTop (𝓝 V) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have ht := regScale_zero.sqrt
  rw [Real.sqrt_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨N,?_⟩
  intro i hi j hj
  cases le_total (regScale j) (regScale i) with
  | inl h => rw [dist_eq_norm]; exact (regularized_distance hS A _ _ h).trans_lt (hN i hi)
  | inr h => rw [dist_comm,dist_eq_norm]; exact (regularized_distance hS A _ _ h).trans_lt (hN j hj)

/-- The adjoint of the filtered amplitude, as an operator-norm limit. -/
def jointAdjoint (hS : S.IsPositive) (A : G →L[ℂ] H) : H →L[ℂ] G := (regularized_limit hS A).choose

theorem joint_limit : Tendsto (fun k => regularizedAdjoint hS A (regScale_pos k))
    atTop (𝓝 (jointAdjoint hS A)) := (regularized_limit hS A).choose_spec

theorem joint_apply_limit (x : H) :
    Tendsto (fun k => regularizedAdjoint hS A (regScale_pos k) x) atTop
      (𝓝 (jointAdjoint hS A x)) :=
  ((continuous_id.clm_apply continuous_const : Continuous (fun w : H →L[ℂ] G => w x)).tendsto
    _).comp (joint_limit hS A)

theorem joint_equation (x : H) :
    jointAdjoint hS A (S x) = adjoint A (S x - A (jointAdjoint hS A x)) := by
  have ht := joint_apply_limit hS A x
  have hl := ((adjoint A).continuous.tendsto _).comp
    ((tendsto_const_nhds (x := S x)).sub ((A.continuous.tendsto _).comp ht))
  have hz := (Complex.continuous_ofReal.continuousAt.tendsto.comp regScale_zero).smul ht
  rw [Complex.ofReal_zero,zero_smul] at hz
  have he := hl.sub hz
  rw [sub_zero] at he
  apply tendsto_nhds_unique (joint_apply_limit hS A (S x))
  exact he.congr' (Eventually.of_forall fun k =>
    (regularized_equation hS A (regScale_pos k) x).symm)

theorem joint_quarter_form (x : H) :
    4 * ‖jointAdjoint hS A x‖^2 ≤ (inner ℂ (S x) x).re :=
  le_of_tendsto (tendsto_const_nhds.mul ((joint_apply_limit hS A x).norm.pow 2))
    (Eventually.of_forall fun k => filter_quarter_form S hS A _ (regScale_pos k)
      (regularized_equation hS A (regScale_pos k)) x)

def jointAmplitude (hS : S.IsPositive) (A : G →L[ℂ] H) : G →L[ℂ] H := adjoint (jointAdjoint hS A)

theorem joint_domination :
    (jointAmplitude hS A).comp (adjoint (jointAmplitude hS A)) ≤ (1/4:ℝ) • S := by
  unfold jointAmplitude
  rw [adjoint_adjoint]
  have hc : Continuous (fun V : H →L[ℂ] G => (adjoint V).comp V) :=
    adjoint.continuous.clm_comp continuous_id
  exact le_of_tendsto ((hc.tendsto _).comp (joint_limit hS A))
    (Eventually.of_forall fun k => regularized_domination hS A (regScale_pos k))

end CVQKD.Discrete
