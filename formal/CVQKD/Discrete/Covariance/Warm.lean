import CVQKD.Discrete.Covariance.Window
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

theorem scale_thermal {r t : ℝ} (h : 0 ≤ r) (h1 : r < 1) (ht : 0 < t) (k : ℕ) :
    (thermalWeight r k)^t = thermalPower r t * thermalWeight (r^t) k := by
  have hh : 0 < 1-r^t := sub_pos.mpr (Real.rpow_lt_one h h1 ht)
  rw [thermalWeight,Real.mul_rpow (by linarith) (pow_nonneg h k),
    thermalPower,thermalWeight,← Real.rpow_natCast_mul h,← Real.rpow_mul_natCast h,mul_comm (k:ℝ)]
  field_simp

theorem squeezed_warm {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ × ℕ) :
    let S := squeezing w hw
    operator (squeezedThermalOperator a b w hw) (S (twoModeBasis k)) =
      (twoModeThermalWeight a b k : ℂ) • S (twoModeBasis k) := by
  intro S
  rw [squeezedThermalOperator_apply]
  change S (operator (twoModeThermalOperator a b)
    ((S : Space (ABModes 1) →L[ℂ] Space (ABModes 1)).adjoint (S (twoModeBasis k)))) = _
  rw [S.adjoint_eq_symm]
  change S (operator (twoModeThermalOperator a b) (S.symm (S (twoModeBasis k)))) = _
  rw [S.symm_apply_apply,twoModeThermalOperator_eigen ha ha' hb hb',map_smul]

def warmFirst (Λ : ParameterMatrix) (x : ℝ) := unconditionalFirstRatio Λ ^ (1-x)
def warmSecond (Λ : ParameterMatrix) (x : ℝ) := unconditionalSecondRatio Λ ^ (1-x)

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ in
theorem warm_weights {x : ℝ} (hx : x < 1) (k : ℕ × ℕ) :
    (unconditionalWeight Λ k)^(1-x) =
      marginalPower 1 Λ (1-x) * twoModeThermalWeight (warmFirst Λ x) (warmSecond Λ x) k := by
  have h := unconditionalFirstRatio_nonneg Λ hΛ
  have h' := unconditionalFirstRatio_lt_one Λ hΛ
  have g := unconditionalSecondRatio_nonneg Λ hΛ
  have g' := unconditionalSecondRatio_lt_one Λ hΛ
  rw [unconditionalWeight,twoModeThermalWeight_eq,Real.mul_rpow
    (thermalWeight_nonneg h h' _) (thermalWeight_nonneg g g' _),scale_thermal h h' (sub_pos.mpr hx),
    scale_thermal g g' (sub_pos.mpr hx),twoModeThermalWeight_eq,marginalPower,pow_one,
    warmFirst,warmSecond]
  ring

include hΛ in
theorem warm_kernel {x : ℝ} (hx : x < 1) (z : ℂ) (y : Outcome 1) :
    let u := (z,conj (y 0))
    HasSum (weightedKernel Λ x z y)
      (marginalPower 1 Λ (1-x) * (squeezedThermalKernel (warmFirst Λ x) (warmSecond Λ x)
        (unconditionalSqueezing Λ) u u).re) := by
  intro u
  have ha := unconditionalFirstRatio_nonneg Λ hΛ
  have ha' := unconditionalFirstRatio_lt_one Λ hΛ
  have hb := unconditionalSecondRatio_nonneg Λ hΛ
  have hb' := unconditionalSecondRatio_lt_one Λ hΛ
  have hw := unconditionalSqueezing_norm_lt_one Λ hΛ
  have ht := sub_pos.mpr hx
  have a : 0 ≤ warmFirst Λ x := Real.rpow_nonneg ha _
  have b : 0 ≤ warmSecond Λ x := Real.rpow_nonneg hb _
  have a' : warmFirst Λ x < 1 := Real.rpow_lt_one ha ha' ht
  have b' : warmSecond Λ x < 1 := Real.rpow_lt_one hb hb' ht
  rw [← squeezedThermalOperator_kernel a a' b b' hw]
  have hs := unitary_eigen_sum twoModeBasis (squeezing _ hw)
    (operator (squeezedThermalOperator _ _ _ hw))
    (twoModeThermalWeight (warmFirst Λ x) (warmSecond Λ x))
    (squeezed_warm a a' b b' hw) (twoModeCoherent u)
  refine (hs.mul_left (marginalPower 1 Λ (1-x))).congr_fun fun k => ?_
  dsimp only [weightedKernel]
  rw [warm_weights hΛ hx, mul_assoc]
  rfl

end CVQKD.Discrete
