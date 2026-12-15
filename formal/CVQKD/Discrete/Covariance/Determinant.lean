import CVQKD.Discrete.Covariance.Laplace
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

/-- Variance of the linear combination of the two heterodyne outcomes
tested by the conditional thermal power. -/
def residualVariance (a b : ℝ) (w d : ℂ) : ℝ :=
  1 + (a/(1-a)*‖1-conj w*d‖^2 + 1/(1-b)*‖d-w‖^2) / (1-‖w‖^2)

theorem residualVariance_one {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb' : b < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (d : ℂ) : 1 ≤ residualVariance a b w d := by
  have hh : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have h1 := sub_pos.mpr ha'
  have h2 := sub_pos.mpr hb'
  unfold residualVariance
  exact le_add_of_nonneg_right (by positivity)

theorem added_precision (A B t : ℝ) (Z d : ℂ) :
    (A+t)*(B+t*‖d‖^2) - ‖Z + ↑t*d‖^2 =
    (A*B-‖Z‖^2) + t*(B + A*‖d‖^2 - 2*(conj d*Z).re) := by
  rw [norm_add_sq_real, norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  simp only [RCLike.re_eq_complex_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im]
  ring

theorem squeezed_precision_det {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    (1-squeezedThermalCoeffA a b w)*(1-squeezedThermalCoeffB a b w) -
      ‖squeezedThermalCoeffZ a b w‖^2 = squeezedThermalCoeffC a b w := by
  have hg := squeezedThermalGap_pos ha ha' hb hb' hw
  unfold squeezedThermalCoeffA squeezedThermalCoeffB squeezedThermalCoeffZ squeezedThermalCoeffC
  rw [norm_div, norm_mul,div_pow,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,sq_abs,sq_abs]
  field_simp
  unfold squeezedThermalGap
  ring

theorem transverse_norm (w d : ℂ) :
    ‖1-conj w*d‖^2 = 1 + ‖w‖^2 * ‖d‖^2 - 2*(conj d*w).re ∧
    ‖d-w‖^2 = ‖d‖^2 + ‖w‖^2 - 2*(conj d*w).re := by
  constructor <;> rw [norm_sub_sq_real,real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  all_goals simp only [norm_one,one_pow,norm_mul,mul_pow,RCLike.norm_conj,map_one,
    RCLike.re_eq_complex_re,mul_one,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  all_goals ring

theorem precision_residual {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) {w : ℂ} (hw : ‖w‖ < 1) (d : ℂ) :
    (1-squeezedThermalCoeffB a b w) + (1-squeezedThermalCoeffA a b w)*‖d‖^2 -
      2*(conj d*squeezedThermalCoeffZ a b w).re =
    squeezedThermalCoeffC a b w * residualVariance a b w d := by
  have hg := squeezedThermalGap_pos ha ha' hb hb' hw
  have hu : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have ha0 := sub_pos.mpr ha'
  have hb0 := sub_pos.mpr hb'
  unfold squeezedThermalCoeffA squeezedThermalCoeffB squeezedThermalCoeffZ
    squeezedThermalCoeffC residualVariance
  rw [(transverse_norm w d).1,(transverse_norm w d).2,← mul_div_assoc,← mul_assoc,
    Complex.div_ofReal_re,mul_comm (conj d*w) (↑(1-a*b) : ℂ),Complex.re_ofReal_mul]
  field_simp
  unfold squeezedThermalGap
  ring

end CVQKD.Discrete
