import CVQKD.Discrete.Covariance.Block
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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ in
theorem block_moment {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1)
    (ht : conditionalRatio Λ ^ x ≤ r) (y : Outcome n) :
    (∏ i, oneMoment Λ x (recordCopy n y i)) ≤
      ENNReal.ofReal ((jointMoment Λ x r)^n) *
        ENNReal.ofReal (gaussianDensity n (windowVar Λ x r) y) := by
  have hv : 0 < windowVar Λ x r := inv_pos.mpr (window_facts hΛ hr hr' hx).2.1
  have hp := jointMoment_nonneg hΛ hr hr' hx
  refine le_trans (Finset.prod_le_prod' (fun i _ =>
    oneMoment_gaussian hΛ hr hr' hx ht (recordCopy n y i))) ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow hp, gaussianDensity_record_product,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (gaussianDensity_strictPositive 1 hv _).le)]

include hΛ hn in
theorem joint_filter_cost {K : Type*} (d : HilbertBasis K ℂ (Space (Fin n)))
    {R x r : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hx' : x < 1) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : conditionalRatio Λ ^ x ≤ r) :
    filterCost hn hΛ hR d ≤ ENNReal.ofReal (R^(-x) * (jointMoment Λ x r)^n) := by
  refine le_trans (column_majorant hΛ hn d hR hx (by linarith)
    (finiteUnconditionalWeight n Λ) (finiteUnconditionalColumn n Λ)
    (finiteConditionalWeight n Λ) (finiteConditionalColumn n Λ)
    (finiteUnconditionalWeight_nonneg n Λ hΛ) (finiteConditionalWeight_nonneg n Λ hΛ)
    (fun i j => by rw [finiteUnconditionalColumn_gram n Λ hΛ]; by_cases hi : i = j <;> simp [hi])
    (fun y i j => by rw [finiteConditionalColumn_gram n Λ hΛ]; by_cases hi : i = j <;> simp [hi])
    (finiteUnconditionalColumn_hasSum n hn Λ hΛ) (finiteConditionalColumn_hasSum n hn Λ hΛ)) ?_
  have hv : 0 < windowVar Λ x r := inv_pos.mpr (window_facts hΛ hr hr' hx').2.1
  have hg : (∫⁻ y : Outcome n, ENNReal.ofReal (gaussianDensity n (windowVar Λ x r) y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianDensity n hv)
      (Eventually.of_forall (fun y => (gaussianDensity_strictPositive n hv y).le)),
      integral_gaussianDensity n hv,ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),← mul_one (ENNReal.ofReal _ * _),
    ← hg,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro y
  dsimp only
  rw [block_cost hΛ hR, mul_assoc]
  exact mul_le_mul' le_rfl (block_moment hΛ hr hr' hx' ht y)

end CVQKD.Discrete
