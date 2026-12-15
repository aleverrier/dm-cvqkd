import CVQKD.Discrete.Correction.Hyperbolic
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

def thermalReciprocal (s t : ℝ) := 1/(1-t^s)

theorem thermalReciprocal_at {t s : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hs : 0 < s) :
    ContinuousAt (thermalReciprocal s) t := by
  have he : ContinuousAt (fun y : ℝ => y^s) t :=
    continuousAt_id.rpow_const (Or.inr hs.le)
  exact continuousAt_const.div (continuousAt_const.sub he)
    (sub_pos.mpr (Real.rpow_lt_one ht ht' hs)).ne'

theorem thermalReciprocal_deriv {t s : ℝ} (ht : 0 < t) (ht' : t < 1) (hs : 0 < s) :
    HasDerivAt (thermalReciprocal s) (s*t^s/((1-t^s)^2*t)) t := by
  have hp := sub_pos.mpr (Real.rpow_lt_one ht.le ht' hs)
  have he := (hasDerivAt_const t (1 : ℝ)).sub
    (Real.hasDerivAt_rpow_const (x := t) (p := s) (Or.inl ht.ne'))
  convert! (hasDerivAt_const t (1 : ℝ)).div he hp.ne' using 1
  simp only [Pi.sub_apply, zero_mul,one_mul,zero_sub,neg_neg]
  rw [Real.rpow_sub_one ht.ne']
  field_simp

theorem reciprocal_difference {a b t u : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u < 1) :
    thermalReciprocal a t - thermalReciprocal b t ≤
      thermalReciprocal a u - thermalReciprocal b u := by
  have hb := ha.trans_le hab
  let f := fun y => thermalReciprocal a y - thermalReciprocal b y
  have hd (y : ℝ) (hy : y ∈ interior (Set.Icc (0:ℝ) u)) :
      HasDerivAt f (a*y^a/((1-y^a)^2*y) - b*y^b/((1-y^b)^2*y)) y := by
    rw [interior_Icc] at hy
    exact (thermalReciprocal_deriv hy.1 (hy.2.trans hu) ha).sub
      (thermalReciprocal_deriv hy.1 (hy.2.trans hu) hb)
  have hm : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy
      exact ((thermalReciprocal_at hy.1 (hy.2.trans_lt hu) ha).sub
        (thermalReciprocal_at hy.1 (hy.2.trans_lt hu) hb)).continuousWithinAt
    · exact fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
    intro y hy
    rw [(hd y hy).deriv,sub_nonneg]
    rw [interior_Icc] at hy
    have h := hy.2.trans hu
    have hp := sub_pos.mpr (Real.rpow_lt_one hy.1.le h ha)
    have hq := sub_pos.mpr (Real.rpow_lt_one hy.1.le h hb)
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hq) hy.1) (mul_pos (sq_pos_of_pos hp) hy.1),
      ← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (slope_cross ha hab hy.1 h) hy.1.le
  exact hm ⟨ht,htu⟩ ⟨ht.trans htu,le_rfl⟩ htu

end CVQKD.Discrete
