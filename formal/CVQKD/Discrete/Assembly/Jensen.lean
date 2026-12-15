import CVQKD.Discrete.Moment.Formula
import CVQKD.Continuous.IntegratedBound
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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

omit [CompleteSpace H] in
/-- The factor on the right is the squared L² norm of the complex
coefficient. The input field is never dephased. -/
theorem coherent_smul {b : X → ℂ} {v : X → H} (hb : MemLp b 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => b x • v x) μ ∧
    ‖∫ x, b x • v x ∂μ‖^2 ≤
      (∫ x, ‖b x‖^2 ∂μ) * (∫ x, ‖v x‖^2 ∂μ) := by
  have bi := (memLp_two_iff_integrable_sq_norm hb.1).mp hb
  have vi := (memLp_two_iff_integrable_sq_norm hv.1).mp hv
  obtain ⟨hi,hc⟩ := CVQKD.Continuous.integrated_sqrt_mul_le bi vi
    (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall (fun _ => sq_nonneg _))
  have he (x : X) : Real.sqrt (‖b x‖^2 * ‖v x‖^2) = ‖b x • v x‖ := by
    rw [← mul_pow,Real.sqrt_sq (by positivity),norm_smul]
  simp_rw [he] at hi hc
  refine ⟨(integrable_norm_iff (hb.1.smul hv.1)).mp hi,?_⟩
  have h := (norm_integral_le_integral_norm (fun x => b x • v x)).trans hc
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

theorem coherent_test {b : X → ℂ} {v : X → H} (hb : MemLp b 2 μ) (hv : MemLp v 2 μ)
    (R : H →L[ℂ] G) {c : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c) :
    ‖R (∫ x, b x • v x ∂μ)‖^2 ≤ c * ∫ x, ‖R (v x)‖^2 ∂μ := by
  rw [← R.integral_comp_comm (coherent_smul hb hv).1]
  simp only [map_smul]
  have hi : MemLp (fun x => R (v x)) 2 μ := R.comp_memLp' hv
  exact (coherent_smul hb hi).2.trans
    (mul_le_mul_of_nonneg_right hc (integral_nonneg (fun _ => sq_nonneg _)))

end CVQKD.Discrete
