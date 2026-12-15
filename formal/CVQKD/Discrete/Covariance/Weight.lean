import CVQKD.Discrete.Covariance.Slice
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

theorem shadow_coefficient {r t p x : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ht' : t < 1)
    (hp : 0 ≤ p) (h : t^x ≤ r) (j : ℕ) (u : ℝ) :
    (thermalWeight t j / (1*p))^x * (u^2 / p) ≤
      ((1-t)^x / r * p^(-x) / p) * (r*r^j*u^2) := by
  have hh : (t^j)^x ≤ r^j := by
    rw [← Real.rpow_natCast_mul ht, mul_comm,Real.rpow_mul ht,Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg ht x) h j
  rw [one_mul,Real.div_rpow (thermalWeight_nonneg ht ht' j) hp,thermalWeight,
    Real.mul_rpow (sub_nonneg.mpr ht'.le) (pow_nonneg ht j)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (Real.rpow_nonneg (sub_nonneg.mpr ht'.le) _)) (Real.rpow_nonneg hp _))
        (div_nonneg (sq_nonneg _) hp)) ?_
  rw [Real.rpow_neg hp]
  exact le_of_eq (by field_simp [hr.ne'])

def oneCost (Λ : ParameterMatrix) (x : ℝ) (y : Outcome 1) (k : ℕ × ℕ) (j : ℕ) :=
  columnMoment 1 x (unconditionalWeight Λ) (unconditionalEveColumn Λ)
    (thermalWeight (conditionalRatio Λ)) (oneCopyEveColumn Λ y) k j

def weightedKernel (Λ : ParameterMatrix) (x : ℝ) (z : ℂ) (y : Outcome 1) (k : ℕ × ℕ) :=
  (unconditionalWeight Λ k)^(1-x) *
    ‖inner ℂ (squeezedColumn Λ k) (twoModeCoherent (z,conj (y 0)))‖^2

theorem scalar_normalize {p x : ℝ} (hp : 0 ≤ p) (hx : x < 1) :
    p^(-x) / p * p^2 = p^(1-x) := by
  rcases hp.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow (sub_pos.mpr hx).ne']
    simp
  rw [sub_eq_add_neg,Real.rpow_add he,Real.rpow_one]
  field_simp

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ in
theorem slice_kernel {x r : ℝ} (hx : x < 1)
    (y : Outcome 1) (z : ℂ) (k : ℕ × ℕ) :
    let p := unconditionalWeight Λ k
    let m := conditionalDisplacement Λ y
    let g := gaussianDensity 1 (bobVariance Λ) y
    let c := (1-conditionalRatio Λ)^x / r
    g * ((c * p^(-x) / p) *
      (testWindow r m z * ‖inner ℂ (oneModeCoherent z) (honestSlice Λ y k)‖^2)) =
        c * Real.pi⁻¹ * testWindow r m z * weightedKernel Λ x z y k := by
  dsimp only [weightedKernel]
  rw [← scalar_normalize (unconditionalWeight_nonneg Λ hΛ k) hx]
  have ht := slice_optical hΛ y z k
  generalize (1 - conditionalRatio Λ)^x / r = c
  linear_combination c * testWindow r (conditionalDisplacement Λ y) z *
    (unconditionalWeight Λ k ^ (-x) / unconditionalWeight Λ k) * ht

end CVQKD.Discrete
