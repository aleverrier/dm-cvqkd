import CVQKD.Discrete.Moment.Thermal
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

def marginalPower (n : ℕ) (Λ : ParameterMatrix) (z : ℝ) :=
  (thermalPower (unconditionalFirstRatio Λ) z * thermalPower (unconditionalSecondRatio Λ) z)^n

def conditionalPower (n : ℕ) (Λ : ParameterMatrix) (z : ℝ) :=
  thermalPower (conditionalRatio Λ) z ^ n

/-- All balancing parameters are real. In particular c may be chosen
separately at each parameter without a measurable selection. -/
def errorFormula (n : ℕ) (Λ : ParameterMatrix) (R x a b c : ℝ) :=
  (c^a / a) * R^((-x)*a) * marginalPower n Λ ((-x)*a+1) +
    ((c⁻¹)^b / b) * conditionalPower n Λ (x*b+1)

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (n : ℕ)
include hΛ

theorem marginal_power_sum {z : ℝ} (hz : 0 < z) :
    HasSum (fun i => (finiteUnconditionalWeight n Λ i)^z) (marginalPower n Λ z) :=
  product_power_sum n (unconditionalWeight_nonneg Λ hΛ)
    (two_thermal_power_sum (unconditionalFirstRatio_nonneg Λ hΛ)
      (unconditionalFirstRatio_lt_one Λ hΛ) (unconditionalSecondRatio_nonneg Λ hΛ)
      (unconditionalSecondRatio_lt_one Λ hΛ) hz)

theorem conditional_power_sum {z : ℝ} (hz : 0 < z) :
    HasSum (fun i => (finiteConditionalWeight n Λ i)^z) (conditionalPower n Λ z) :=
  product_power_sum n (thermalWeight_nonneg (conditionalRatio_nonneg Λ hΛ)
    (conditionalRatio_lt_one Λ hΛ))
    (thermal_power_sum (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ) hz)

end CVQKD.Discrete
