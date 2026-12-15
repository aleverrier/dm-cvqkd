import CVQKD.Discrete.Covariance.Security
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

def modeGap (a b u : ℝ) := 1-a+a*(1-b)*u

def condRatio (a b u : ℝ) := a*(1-u)/(1-a*b*u)

def optShift (a b : ℝ) (w : ℂ) := w * ↑((1-a*b) / modeGap a b (‖w‖^2))

theorem modeGap_pos {a b u : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb' : b < 1) (hu : 0 ≤ u) :
    0 < modeGap a b u :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr ha') (mul_nonneg (mul_nonneg ha
    (sub_nonneg.mpr hb'.le)) hu)

theorem shift_ratio {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    squeezedThermalCoeffZ a b w / (↑(1-squeezedThermalCoeffA a b w : ℝ) : ℂ) =
      optShift a b w := by
  have hg := squeezedThermalGap_pos ha ha' hb hb' hw
  have hp := modeGap_pos ha ha' hb' (sq_nonneg ‖w‖)
  have he : 1 - squeezedThermalCoeffA a b w =
      modeGap a b (‖w‖^2) / squeezedThermalGap a b w := by
    unfold squeezedThermalCoeffA
    field_simp
    unfold squeezedThermalGap modeGap
    ring
  rw [he,squeezedThermalCoeffZ,optShift,Complex.ofReal_div,Complex.ofReal_div]
  have hg' := Complex.ofReal_ne_zero.mpr hg.ne'
  have hp' := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ in
theorem physical_shift :
    let a := unconditionalFirstRatio Λ
    let b := unconditionalSecondRatio Λ
    let w := unconditionalSqueezing Λ
    conditionalRatio Λ = condRatio a b (‖w‖^2) ∧ drift Λ = optShift a b w := by
  let a := unconditionalFirstRatio Λ
  let b := unconditionalSecondRatio Λ
  let w := unconditionalSqueezing Λ
  have he : conditionalRatio Λ = squeezedThermalCoeffA a b w := by
    rw [conditionalRatio_eq_precision Λ hΛ]
    exact (unconditional_squeezedCoeffA Λ hΛ).symm
  refine ⟨he,?_⟩
  have hs := shift_ratio (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
    (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ)
    (unconditionalSqueezing_norm_lt_one Λ hΛ)
  rw [unconditional_squeezedCoeffZ Λ hΛ,unconditional_squeezedCoeffA Λ hΛ,sub_sub_cancel] at hs
  exact (conditionalShift_eq_precision Λ hΛ).trans hs

end CVQKD.Discrete
