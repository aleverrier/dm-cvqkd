import CVQKD.Discrete.Covariance.Tensor
import CVQKD.Discrete.Covariance.Residual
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
theorem block_cost {R : ℝ} (hR : 0 < R) (x : ℝ) (y : Outcome n) :
    ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
      (∑' k, ∑' j, ENNReal.ofReal (columnMoment R x (finiteUnconditionalWeight n Λ)
        (finiteUnconditionalColumn n Λ) (finiteConditionalWeight n Λ)
        (finiteConditionalColumn n Λ y) k j)) =
      ENNReal.ofReal (R^(-x)) * ∏ i, oneMoment Λ x (recordCopy n y i) := by
  let f (i : Fin n) (k : ℕ × ℕ) (j : ℕ) :=
    ENNReal.ofReal (oneCost Λ x (recordCopy n y i) k j)
  have he (k : Fin n → ℕ × ℕ) (j : Fin n → ℕ) :
      ENNReal.ofReal (columnMoment R x (finiteUnconditionalWeight n Λ)
        (finiteUnconditionalColumn n Λ) (finiteConditionalWeight n Λ)
        (finiteConditionalColumn n Λ y) k j) =
       ENNReal.ofReal (R^(-x)) * ∏ i, f i (k i) (j i) := by
    rw [product_cost hΛ hR, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => oneCost_nonneg hΛ _ _ _ _)]
  simp_rw [he, ENNReal.tsum_mul_left]
  rw [tsum_finite_pairs n f,gaussianDensity_record_product,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (gaussianDensity_strictPositive 1
      (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) _).le), mul_left_comm]
  unfold oneMoment
  rw [Finset.prod_mul_distrib]

include hΛ in
theorem jointMoment_nonneg {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1) :
    0 ≤ jointMoment Λ x r := by
  have hm := (marginal_power_sum hΛ 1 (sub_pos.mpr hx)).nonneg
    (fun i => Real.rpow_nonneg (finiteUnconditionalWeight_nonneg 1 Λ hΛ i) _)
  have h := (sub_pos.mpr (conditionalRatio_lt_one Λ hΛ)).le
  have hp := sub_nonneg.mpr hr'
  have hw := zero_le_one.trans (warm_facts hΛ hx).2.2.1
  unfold jointMoment
  positivity

end CVQKD.Discrete
