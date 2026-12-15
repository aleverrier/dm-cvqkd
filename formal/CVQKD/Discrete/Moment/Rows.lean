import CVQKD.Discrete.Gaussian.Connection
import CVQKD.Components.FiniteCopySpectra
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

theorem spectral_action {ρ : HermitianTC H} (q : J → ℝ) (e : J → H)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ) (x : H) :
    HasSum (fun j => q j • (inner ℂ (e j) x • e j)) (operator ρ x) := by
  have t := (ContinuousLinearMap.apply ℂ H x).hasSum (operatorCLM.hasSum ht)
  change HasSum (fun j => operator (q j • rankOneHermitian (e j)) x) (operator ρ x) at t
  simpa only [map_smul,smul_apply,rankOneHermitian_operator,rankOne_apply] using t

theorem spectral_norm (A : G →L[ℂ] H) {ρ : HermitianTC H}
    (hρ : operator ρ = A ∘L adjoint A) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j) (e : J → H)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ) (x : H) :
    ENNReal.ofReal (‖adjoint A x‖^2) = ∑' j, ENNReal.ofReal (q j) *
      ENNReal.ofReal (‖inner ℂ (e j) x‖^2) := by
  have t := Complex.reCLM.hasSum ((innerSL ℂ x).hasSum (spectral_action q e ht x))
  have hs : HasSum (fun j => q j * ‖inner ℂ (e j) x‖^2) (‖adjoint A x‖^2) := by
    have hz (v : H) (a : ℝ) :
        (inner ℂ x (a • (inner ℂ v x • v))).re = a * ‖inner ℂ v x‖^2 := by
      rw [← Complex.coe_smul,inner_smul_right,inner_smul_right,
        ← inner_conj_symm x v,Complex.mul_conj,Complex.re_ofReal_mul,
        Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    simp only [innerSL_apply_apply,Complex.reCLM_apply,hz,hρ,comp_apply] at t
    rw [← adjoint_inner_left,show (inner ℂ (adjoint A x) (adjoint A x)).re = _ from
      (norm_sq_eq_re_inner (𝕜 := ℂ) (adjoint A x)).symm] at t
    exact t
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hq j)
    (sq_nonneg _)) hs.summable]
  exact tsum_congr fun j => ENNReal.ofReal_mul (hq j)


variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

/-- The residual of a positive left eigendirection factors through
the conditional density, including when that density has a kernel. -/
theorem row_residual (u : H) {s : ℝ} (hs : 0 < s) (hu : S u = (s:ℂ) • u) :
    ∃ z : H, adjoint A u - jointAdjoint hS A u = adjoint A z ∧
      ∀ e : H, ∀ q : ℝ, 0 ≤ q → A (adjoint A e) = (q:ℂ) • e →
        inner ℂ e z = ((q/(s+q) : ℝ):ℂ) * inner ℂ e u := by
  let V := jointAdjoint hS A
  let z := (s:ℂ)⁻¹ • A (V u)
  have hn : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hz : (s:ℂ) • z = A (V u) := smul_inv_smul₀ hn _
  have hv : adjoint A u - V u = adjoint A z := by
    have h : V (S u) = adjoint A (S u - A (V u)) := joint_equation hS A u
    rw [hu,← hz,← smul_sub,map_smul,map_smul,map_sub] at h
    rw [smul_right_injective _ hn h,sub_sub_cancel]
  refine ⟨z,hv,?_⟩
  intro e q hq he
  have hh : (s:ℂ) • z = A (adjoint A u) - A (adjoint A z) := by
    rw [hz,← map_sub,← hv,sub_sub_cancel]
  have hi (w : H) : inner ℂ e (A (adjoint A w)) = (q:ℂ) * inner ℂ e w := by
    rw [← adjoint_inner_left,adjoint_inner_right,he,inner_smul_left,Complex.conj_ofReal]
  have h := congrArg (fun w : H => inner ℂ e w) hh
  simp only [inner_smul_right,inner_sub_right,hi] at h
  have hn' : ((s+q:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ hn'
  rw [← mul_assoc,Complex.ofReal_div,mul_div_cancel₀ _ hn',Complex.ofReal_add]
  linear_combination h

end CVQKD.Discrete
