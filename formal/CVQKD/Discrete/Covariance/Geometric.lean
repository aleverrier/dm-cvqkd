import CVQKD.Discrete.Covariance.Tilt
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

def geometricTilt (r : ℝ) (m : ℂ) :=
  tiltEffect r⁻¹ (tiltCenter r m) (tiltOffset r m)

theorem thermal_tilt {r : ℝ} (h : 0 < r) (h1 : r < 1) (m : ℂ) :
    (1-r : ℂ) • geometricTilt r m =
      (r:ℂ) • operator (displacedThermalOperator r m) := by
  apply operator_eq_of_opticalKernel_eq
  intro α β
  have he : (1-r : ℂ) • geometricTilt r m (oneModeCoherent (β 0)) =
      (r:ℂ) • operator (displacedThermalOperator r m) (oneModeCoherent (β 0)) :=
    bargmann_ext (fun z => tilt_thermal_kernel h h1 m z (β 0))
  rw [oneModeCoherent,oneModeAmplitude_eq] at he
  rw [smul_apply,smul_apply,he]

theorem geometricTilt_basis {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) (k : ℕ) :
    geometricTilt r m (displacement m (oneModeBasis k)) =
      (↑(r * r^k) : ℂ) • displacement m (oneModeBasis k) := by
  rcases h1.eq_or_lt with rfl|hs
  · simp [geometricTilt,tiltEffect,tiltCenter,tiltOffset]
  have hc : (1-r : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs.ne')
  apply smul_right_injective _ hc
  have he := DFunLike.congr_fun (thermal_tilt h hs m) (displacement m (oneModeBasis k))
  rw [smul_apply,smul_apply,displacedThermalOperator_eigen h.le hs,smul_smul] at he
  dsimp only
  rw [he,smul_smul,thermalWeight]
  push_cast
  ring_nf

omit [CompleteSpace H] in
theorem unitary_eigen_sum (b : HilbertBasis I ℂ H) (U : H ≃ₗᵢ[ℂ] H)
    (A : H →L[ℂ] H) (f : I → ℝ)
    (he : ∀ i, A (U (b i)) = (f i:ℂ) • U (b i)) (u : H) :
    HasSum (fun k : I => f k * ‖inner ℂ (U (b k)) u‖^2) (inner ℂ u (A u)).re := by
  have ha := A.hasSum (U.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (b.hasSum_repr (U.symm u)))
  have ht := Complex.hasSum_re ((innerSL ℂ u).hasSum ha)
  change HasSum (fun k => (inner ℂ u (A (U (b.repr (U.symm u) k • b k)))).re)
    (inner ℂ u (A (U (U.symm u)))).re at ht
  rw [U.apply_symm_apply] at ht
  refine ht.congr_fun (fun k => ?_)
  rw [map_smul,map_smul,he,inner_smul_right,inner_smul_right,b.repr_apply_apply,
    ← U.inner_map_map (b k) (U.symm u),U.apply_symm_apply,← inner_conj_symm u (U (b k)),
    mul_left_comm, Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem geometricTilt_sum {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) (u : Mode) :
    HasSum (fun k : ℕ => r * r^k * ‖inner ℂ (displacement m (oneModeBasis k)) u‖^2)
      (inner ℂ u (geometricTilt r m u)).re :=
  unitary_eigen_sum oneModeBasis (displacement m) (geometricTilt r m) (fun k => r*r^k)
    (geometricTilt_basis h h1 m) u


def testWindow (r : ℝ) (m z : ℂ) : ℝ :=
  Real.exp (-(r⁻¹-1) * opticalScore 1 1 z m) / Real.pi

theorem testWindow_pos (r : ℝ) (m z : ℂ) : 0 < testWindow r m z :=
  div_pos (Real.exp_pos _) Real.pi_pos

theorem geometric_parseval {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) (u : Mode) :
    (∑' j : ℕ, ENNReal.ofReal (r * r^j * ‖inner ℂ (displacement m (oneModeBasis j)) u‖^2)) =
      ∫⁻ z : ℂ, ENNReal.ofReal (testWindow r m z * ‖inner ℂ (oneModeCoherent z) u‖^2) := by
  have hs : 0 ≤ r⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ h).mpr h1)
  have he : geometricTilt r m = scoreEffect (r⁻¹-1) 1 1 m := by
    simp [geometricTilt,scoreEffect,scoreShift,tiltCenter,tiltOffset]
  have ht := geometricTilt_sum h h1 m u
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ht.summable,ht.tsum_eq,
    he,scoreEffect_diagonal hs zero_lt_one,
    ofReal_integral_eq_lintegral_ofReal (integrable_scalar_score hs zero_lt_one 1 m u)
      (Eventually.of_forall (fun _ => by dsimp; positivity))]
  rfl

end CVQKD.Discrete
