import CVQKD.Parallel.Probability.ThermalProduct
import CVQKD.Discrete.Moment.Rows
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

open CVQKD.Parallel.Probability

def thermalPower (r z : ℝ) : ℝ := (1-r)^z * (1-r^z)⁻¹

theorem thermal_power_sum {r z : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hz : 0 < z) :
    HasSum (fun k => thermalWeight r k ^ z) (thermalPower r z) := by
  have hh (k : ℕ) : thermalWeight r k ^ z = (1-r)^z * (r^z)^k := by
    rw [thermalWeight,Real.mul_rpow (by linarith) (pow_nonneg h0 k),
      ← Real.rpow_natCast_mul h0,← Real.rpow_mul_natCast h0,mul_comm (k:ℝ)]
  simp_rw [hh]
  exact (hasSum_geometric_of_lt_one (Real.rpow_nonneg h0 _) (Real.rpow_lt_one h0 h1 hz)).mul_left _

theorem two_thermal_power_sum {r s z : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (h2 : 0 ≤ s) (h3 : s < 1) (hz : 0 < z) :
    HasSum (fun k => twoModeThermalWeight r s k ^ z) (thermalPower r z * thermalPower s z) := by
  have hr := thermal_power_sum h0 h1 hz
  have hs := thermal_power_sum h2 h3 hz
  have hp := hr.mul hs (hr.summable.mul_of_nonneg hs.summable
    (fun k => Real.rpow_nonneg (thermalWeight_nonneg h0 h1 k) _)
    (fun k => Real.rpow_nonneg (thermalWeight_nonneg h2 h3 k) _))
  simp_rw [twoModeThermalWeight_eq,Real.mul_rpow (thermalWeight_nonneg h0 h1 _)
    (thermalWeight_nonneg h2 h3 _)]
  exact hp

theorem product_power_sum (n : ℕ) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {z c : ℝ} (hc : HasSum (fun i => p i ^ z) c) :
    HasSum (fun k : Fin n → I => (∏ i, p (k i)) ^ z) (c ^ n) := by
  have hh (k : Fin n → I) (s : Finset (Fin n)) :
      (∏ i ∈ s, p (k i)) ^ z = ∏ i ∈ s, (p (k i)) ^ z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha,Finset.prod_insert ha,
          Real.mul_rpow (hp _) (Finset.prod_nonneg (fun _ _ => hp _)),ih]
  have h := hasSum_fin_product n (fun _ => I) (fun _ i => p i ^ z)
    (fun _ => c) (fun _ => hc) (fun _ i => Real.rpow_nonneg (hp _) _)
  simp_rw [hh]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

end CVQKD.Discrete
