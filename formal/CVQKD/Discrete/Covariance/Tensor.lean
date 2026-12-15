import CVQKD.Discrete.Covariance.Precision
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

theorem power_finite_product {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (x : ℝ) :
    (∏ i, p i)^x = ∏ i, (p i)^x := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,
      Real.mul_rpow (hp _) (Finset.prod_nonneg (fun _ _ => hp _)),ih]

theorem tsum_finite_product (n : ℕ) (f : Fin n → I → ℝ≥0∞) :
    ∑' k : Fin n → I, (∏ i, f i (k i)) = ∏ i, ∑' a, f i a := by
  induction n with
  | zero =>
    let : Unique (Fin 0 → I) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => funext fun i => Fin.elim0 i⟩
    let : Fintype (Fin 0 → I) := Fintype.ofSubsingleton default
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).tsum_eq,ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

theorem tsum_finite_pairs (n : ℕ) (f : Fin n → I → J → ℝ≥0∞) :
    (∑' k : Fin n → I, ∑' j : Fin n → J, ∏ i, f i (k i) (j i)) =
      ∏ i, ∑' a, ∑' b, f i a b := by
  simp_rw [tsum_finite_product]
  exact tsum_finite_product n (fun i a => ∑' b, f i a b)

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ in
theorem oneCost_nonneg (x : ℝ) (y : Outcome 1) (k : ℕ × ℕ) (j : ℕ) :
    0 ≤ oneCost Λ x y k j :=
  columnMoment_nonneg zero_lt_one x _ _ _ _ (unconditionalWeight_nonneg Λ hΛ k)
    (thermalWeight_nonneg (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ) j)

include hΛ in
theorem product_cost {R : ℝ} (hR : 0 < R) (x : ℝ) (y : Outcome n)
    (k : Fin n → ℕ × ℕ) (j : Fin n → ℕ) :
    columnMoment R x (finiteUnconditionalWeight n Λ) (finiteUnconditionalColumn n Λ)
      (finiteConditionalWeight n Λ) (finiteConditionalColumn n Λ y) k j =
    R^(-x) * ∏ i, oneCost Λ x (recordCopy n y i) (k i) (j i) := by
  let p := fun i => unconditionalWeight Λ (k i)
  let q := fun i => thermalWeight (conditionalRatio Λ) (j i)
  have hp (i) : 0 ≤ p i := unconditionalWeight_nonneg Λ hΛ (k i)
  have hq (i) : 0 ≤ q i := thermalWeight_nonneg (conditionalRatio_nonneg Λ hΛ)
    (conditionalRatio_lt_one Λ hΛ) (j i)
  have he : ((∏ i, q i) / (R * ∏ i, p i))^x = R^(-x) * ∏ i, (q i / (1*p i))^x := by
    have hu : (∏ i, q i) / (R * ∏ i, p i) =
        R⁻¹ * ∏ i, (q i / (1*p i)) := by
      simp only [one_mul,Finset.prod_div_distrib]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    have ht (i) : 0 ≤ q i / (1 * p i) := div_nonneg (hq i) (by simpa using hp i)
    rw [hu,Real.mul_rpow (by positivity) (Finset.prod_nonneg (fun i _ => ht i)),
      Real.inv_rpow hR.le, Real.rpow_neg hR.le, power_finite_product _ ht]
  unfold columnMoment finiteUnconditionalWeight finiteConditionalWeight
    finiteConditionalColumn finiteUnconditionalColumn productEveColumn
  rw [copyProduct_inner,norm_prod,← Finset.prod_pow,he]
  simp only [oneCost, columnMoment,Finset.prod_mul_distrib, Finset.prod_div_distrib,p,q]
  ring

end CVQKD.Discrete
