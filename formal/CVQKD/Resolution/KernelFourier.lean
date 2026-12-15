import CVQKD.Resolution.CircularMean
import CVQKD.Resolution.SectorSpan
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric Real
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem circleAverage_zpow (r : ℤ) :
    circleAverage (fun z : ℂ => z ^ r) 0 1 = if r = 0 then 1 else 0 := by
  by_cases hr : r = 0
  · subst r
    simp only [zpow_zero, ite_true]
    exact circleAverage_const (1 : ℂ) 0 1
  rw [if_neg hr, circleAverage_eq_circleIntegral (by norm_num : (1 : ℝ) ≠ 0)]
  have he : (∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • z ^ r) =
      ∮ z in C((0 : ℂ), 1), (z - 0) ^ (r - 1) := by
    apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      simp [h] at hz
    simp only [sub_zero, smul_eq_mul]
    rw [← zpow_neg_one, ← zpow_add₀ hz0]
    congr 1
    omega
  rw [he, circleIntegral.integral_sub_zpow_of_ne (by omega : r - 1 ≠ -1), smul_zero]

theorem circleAverage_conj_pow_mul_pow (l j : ℕ) :
    circleAverage (fun z : ℂ => conj z ^ l * z ^ j) 0 1 = if l = j then 1 else 0 := by
  have he : circleAverage (fun z : ℂ => conj z ^ l * z ^ j) 0 1 =
      circleAverage (fun z : ℂ => z ^ ((j : ℤ) - l)) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hzn
    dsimp only
    rw [← Complex.inv_eq_conj hzn, ← zpow_natCast z j, ← zpow_natCast z⁻¹ l,
      inv_zpow, ← zpow_neg, ← zpow_add₀ hz0]
    congr 1
    omega
  rw [he, circleAverage_zpow]
  by_cases h : l = j
  · subst j
    simp
  · have hne : (j : ℤ) - l ≠ 0 := by omega
    simp only [if_neg hne, if_neg h]

theorem circleAverage_powerSeries_coefficient (c : ℕ → ℂ) (hc : Summable (fun j => ‖c j‖))
    (l : ℕ) :
    circleAverage (fun z : ℂ => conj z ^ l * ∑' j, z ^ j * c j) 0 1 = c l := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let F : ℕ → ℝ → ℂ := fun j θ =>
    conj (circleMap 0 1 θ) ^ l * (circleMap 0 1 θ) ^ j * c j
  have hi (j : ℕ) : Integrable (F j) μ := by
    exact ((by fun_prop : Continuous (F j)).intervalIntegrable 0 (2 * Real.pi)).1
  have hn (j : ℕ) : (∫ θ, ‖F j θ‖ ∂μ) = (2 * Real.pi) * ‖c j‖ := by
    simp [F, μ, norm_pow, integral_const, Measure.real,
      Real.volume_Ioc, Real.pi_pos.le]
  have hs : Summable (fun j => ∫ θ, ‖F j θ‖ ∂μ) := by
    simp_rw [hn]
    exact hc.mul_left _
  have hterm (j : ℕ) : (2 * Real.pi)⁻¹ • (∫ θ, F j θ ∂μ) =
      if l = j then c j else 0 := by
    have h := circleAverage_conj_pow_mul_pow l j
    have he : circleAverage (fun z : ℂ => conj z ^ l * z ^ j * c j) 0 1 =
        (circleAverage (fun z : ℂ => conj z ^ l * z ^ j) 0 1) * c j := by
      simp only [circleAverage_def, intervalIntegral.integral_mul_const, smul_mul_assoc]
    rw [h] at he
    simpa only [circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      F, μ, ite_mul, one_mul, zero_mul] using he
  calc
    _ = (2 * Real.pi)⁻¹ • (∫ θ, ∑' j, F j θ ∂μ) := by
      rw [circleAverage_def, intervalIntegral.integral_of_le (by positivity)]
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun θ => by simp only [F, ← tsum_mul_left, mul_assoc])
    _ = (2 * Real.pi)⁻¹ • (∑' j, ∫ θ, F j θ ∂μ) :=
      congrArg _ (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = ∑' j, (2 * Real.pi)⁻¹ • (∫ θ, F j θ ∂μ) := (tsum_const_smul'' _).symm
    _ = c l := by simp_rw [hterm]; simp

theorem circleAverage_determinant_kernel_coefficient (n : ℕ) (hn : 0 < n)
    (Z A : ParameterMatrix) (hZ : Z ∈ matrixBall) (hA : A ∈ matrixBall) (l : ℕ) :
    circleAverage (fun z : ℂ => conj z ^ l * (1 - Z.conjTranspose * (z • A)).det⁻¹ ^ n) 0 1 =
      inner ℂ (coherentSector n l Z) (coherentSector n l A) := by
  let c : ℕ → ℂ := fun j => inner ℂ (coherentSector n j Z) (coherentSector n j A)
  have hc : Summable (fun j => ‖c j‖) := by
    have hs := summable_mixed_kernelCoeff n hn Z A hZ hA
    convert hs.norm using 1
    funext j
    rw [show c j = inner ℂ (coherentSector n j Z) (coherentSector n j A) from rfl,
      coherentSector_inner_kernelCoeff]
  have he : circleAverage
      (fun z : ℂ => conj z ^ l * (1 - Z.conjTranspose * (z • A)).det⁻¹ ^ n) 0 1 =
      circleAverage (fun z : ℂ => conj z ^ l * ∑' j, z ^ j * c j) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hz
    dsimp only
    rw [← unnormalizedCoherent_inner n hn Z (z • A) hZ ((matrixBall_phase_iff z hzn A).2 hA),
      unnormalizedCoherent_inner_series n hn Z (z • A) hZ ((matrixBall_phase_iff z hzn A).2 hA)]
    simp only [coherentSector_phase, inner_smul_right, c]
  rw [he]
  exact circleAverage_powerSeries_coefficient c hc l

end CVQKD.Resolution
