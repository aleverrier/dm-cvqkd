import CVQKD.Components.OneModeThermal

/-! The full off-diagonal kernel and eigenvectors of the constructed displaced
thermal operator. Identification with the actual conditional state is separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def displacedThermalOperator (r : ℝ) (m : ℂ) : HermitianTC (Space (Fin 1)) :=
  sandwichMap (displacement m).toLinearIsometry.toContinuousLinearMap (thermalOperator r)

theorem displacedThermalOperator_apply (r : ℝ) (m : ℂ) (x : Space (Fin 1)) :
    operator (displacedThermalOperator r m) x =
      displacement m (operator (thermalOperator r) ((displacement m).symm x)) := by
  rw [displacedThermalOperator, sandwichMap_operator, sandwich]
  change (displacement m : Space (Fin 1) →L[ℂ] Space (Fin 1))
    (operator (thermalOperator r)
      ((displacement m : Space (Fin 1) →L[ℂ] Space (Fin 1)).adjoint x)) = _
  rw [(displacement m).adjoint_eq_symm]
  rfl

theorem displacedThermalOperator_eigen {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m : ℂ) (k : ℕ) : operator (displacedThermalOperator r m) (displacement m (oneModeBasis k)) =
      (thermalWeight r k : ℂ) • displacement m (oneModeBasis k) := by
  rw [displacedThermalOperator_apply, (displacement m).symm_apply_apply,
    thermalOperator_eigen hr0 hr1, map_smul]

def displacedThermalKernel (r : ℝ) (m z w : ℂ) : ℂ :=
  ((1 - r : ℝ) : ℂ) * Complex.exp (
    -((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2 + (r : ℂ) * conj z * w +
      ((1 - r : ℝ) : ℂ) * (conj z * m + conj m * w) -
      ((1 - r : ℝ) : ℂ) * ((‖m‖ ^ 2 : ℝ) : ℂ))

private theorem displacedThermalKernel_phase (r : ℝ) (m z w : ℂ) :
    weylPhase (-m) w * (conj (weylPhase (-m) z) *
      (((1 - r : ℝ) : ℂ) * Complex.exp
        (-((‖z - m‖ ^ 2 + ‖w - m‖ ^ 2 : ℝ) : ℂ) / 2 +
          (r : ℂ) * conj (z - m) * (w - m)))) = displacedThermalKernel r m z w := by
  simp only [weylPhase, ← Complex.exp_conj]
  rw [displacedThermalKernel]
  calc
    _ = ((1 - r : ℝ) : ℂ) *
        (Complex.exp ((-m * conj w - conj (-m) * w) / 2) *
          Complex.exp (conj ((-m * conj z - conj (-m) * z) / 2)) *
          Complex.exp (-((‖z - m‖ ^ 2 + ‖w - m‖ ^ 2 : ℝ) : ℂ) / 2 +
            (r : ℂ) * conj (z - m) * (w - m))) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      simp only [map_div₀, map_sub, map_mul, map_neg, map_ofNat,
        starRingEnd_self_apply, Complex.ofReal_add, oneMode_norm_sq_cast]
      push_cast
      ring

theorem displacedThermalOperator_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m z w : ℂ) :
    inner ℂ (oneModeCoherent z) (operator (displacedThermalOperator r m) (oneModeCoherent w)) =
      displacedThermalKernel r m z w := by
  rw [displacedThermalOperator_apply]
  have hi (x : Space (Fin 1)) : inner ℂ (oneModeCoherent z) (displacement m x) =
      inner ℂ ((displacement m).symm (oneModeCoherent z)) x := by
    simpa only [(displacement m).apply_symm_apply] using
      (displacement m).inner_map_map ((displacement m).symm (oneModeCoherent z)) x
  rw [hi, displacement_symm_coherent, displacement_symm_coherent,
    map_smul, inner_smul_left, inner_smul_right, thermalOperator_kernel hr0 hr1]
  simpa only [mul_left_comm] using displacedThermalKernel_phase r m z w

end CVQKD.Components
