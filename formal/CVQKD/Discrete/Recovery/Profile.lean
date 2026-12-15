import CVQKD.Discrete.Recovery.RecordKets

/-! Charges and acceptance are evaluated on the original samples. The
additional measurable test can include, for example, energy constraints. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {n m l : ℕ}

structure ScoreTest (n m l : ℕ) where
  q : Fin m → ℂ
  h : ℝ
  a : ℝ
  τ : ℝ
  cap : ℝ
  base : ℝ
  radius : Fin l → ℝ
  inc : Fin l → ℝ
  count : Fin l → ℕ
  nonneg : ∀ k, 0 ≤ inc k
  extra : (Fin n → Fin m) → Set (Outcome n)
  measurable_extra : ∀ r, MeasurableSet (extra r)

namespace ScoreTest
variable (T : ScoreTest n m l)

def hit (k : Fin l) (z : ℂ) : ℝ := if T.radius k < ‖z‖ then 1 else 0

def price (z : ℂ) : ℝ := T.base + ∑ k, T.inc k * T.hit k z

def profile (y : Outcome n) : Prop :=
  (∀ i, ‖y i‖ ≤ T.cap) ∧ ∀ k, ∑ i, T.hit k (y i) ≤ (T.count k : ℝ)

def cost : ℝ := n * T.base + ∑ k, T.inc k * T.count k

def exponent (s : ℝ) : ℝ := s * (n * T.τ) + T.cost

def accepted (r : Fin n → Fin m) : Set (Outcome n) :=
  {y | T.profile y ∧ (∑ i, opticalScore T.h T.a (T.q (r i)) (y i)) ≤ n * T.τ ∧
    y ∈ T.extra r}

/-- The only comparison test is on a finite matrix at a single Bob outcome. -/
def DiskBound (s : ℝ) (L : Levels m →L[ℂ] Levels m) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ T.cap →
    ‖(phasedMap s T.h T.a z T.q L).comp (scoreFactor m s T.h T.a z)‖ ^ 2 ≤
      Real.exp (T.price z)

theorem measurable_accepted (r : Fin n → Fin m) : MeasurableSet (T.accepted r) := by
  have hc (i : Fin n) : Continuous (fun y : Outcome n => y i) :=
    PiLp.continuous_apply 2 _ i
  simp only [accepted, profile, Set.ofPred_and, Set.ofPred_forall]
  refine ((MeasurableSet.iInter fun i => measurableSet_le (hc i).norm.measurable
    measurable_const).inter (MeasurableSet.iInter fun k =>
      measurableSet_le ?_ measurable_const)).inter
        ((measurableSet_le ?_ measurable_const).inter (T.measurable_extra r))
  · exact Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (measurableSet_lt measurable_const (hc i).norm.measurable)
        measurable_const measurable_const
  · apply Finset.measurable_fun_sum
    intro i _
    unfold opticalScore
    exact (continuous_const.add ((hc i).norm.pow 2) |>.sub
      (continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.mul (hc i))))).measurable

theorem profile_cost (y : Outcome n) (hy : T.profile y) :
    (∏ i, ENNReal.ofReal (Real.exp (T.price (y i)))) ≤ ENNReal.ofReal (Real.exp T.cost) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  unfold price cost
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hy.2 k) (T.nonneg k)

theorem charge_accepted {s : ℝ} (hs : 0 ≤ s) (y : Outcome n)
    (w : (Fin n → Fin m) → Outcome n → ℝ≥0∞) :
    ∑ r, (T.accepted r).indicator (w r) y ≤ ENNReal.ofReal (Real.exp (s * (n * T.τ))) *
      ∑ r, samplePrice s T.h T.a T.q (WithLp.ofLp y) r * w r y := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : y ∈ T.accepted r
  · rw [Set.indicator_of_mem hr, ← mul_assoc]
    apply le_mul_of_one_le_left'
    unfold samplePrice scoreWeight
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ← Real.exp_sum, ← Finset.mul_sum, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    apply ENNReal.one_le_ofReal.mpr
    apply Real.one_le_exp_iff.mpr
    rw [neg_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hr.2.1 hs)
  · rw [Set.indicator_of_notMem hr]
    exact bot_le

end ScoreTest

end CVQKD.Discrete
