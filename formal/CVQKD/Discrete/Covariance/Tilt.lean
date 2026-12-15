import CVQKD.Discrete.Covariance.Moment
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

def tiltCenter (r : ℝ) (m : ℂ) : ℂ := ↑(r⁻¹ - 1) * m

def tiltOffset (r : ℝ) (m : ℂ) : ℝ := (r⁻¹ - 1) * ‖m‖^2

theorem tilt_valid {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) :
    ValidTilt r⁻¹ (tiltCenter r m) := by
  rcases h1.eq_or_lt with rfl|h'
  · exact Or.inr (by simp [tiltCenter])
  exact Or.inl (one_lt_inv₀ h |>.mpr h')

theorem tilt_thermal_kernel {r : ℝ} (h : 0 < r) (h1 : r < 1) (m z t : ℂ) :
    bargmann z ((1-r : ℂ) • tiltEffect r⁻¹ (tiltCenter r m) (tiltOffset r m)
      (oneModeCoherent t)) =
      bargmann z ((r:ℂ) • operator (displacedThermalOperator r m) (oneModeCoherent t)) := by
  rw [map_smul,map_smul,bargmann_tilt_coherent (tilt_valid h h1.le m),bargmann_coherent,
    bargmann_apply,displacedThermalOperator_kernel h.le h1,displacedThermalKernel]
  simp only [smul_eq_mul,tiltCenter,tiltOffset,Complex.ofReal_exp,map_mul,Complex.conj_ofReal,
    starRingEnd_self_apply,RCLike.norm_conj]
  push_cast
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  rw [div_inv_eq_mul, div_inv_eq_mul]
  have hs : conj m * m = ((‖m‖^2 : ℝ):ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_pow] at hs
  rw [show ∀ a b c : ℂ, a * b * c = b * (a * c) from fun _ _ _ => by ring,
      ← Complex.exp_add]
  conv_rhs => rhs; rw [mul_left_comm, ← Complex.exp_add]
  rw [mul_left_comm]
  congr 3
  rw [← hs]
  field_simp
  ring

end CVQKD.Discrete
