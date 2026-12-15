import CVQKD.Discrete.Assembly.Uniform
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

def waveError (n : ℕ) (R : ℝ) (Λ : ParameterMatrix) : Wave n :=
  originalWave n Λ - filteredWave n R Λ

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
  {R : ℝ} (hR : 0 < R)
include hΛ hn hR

theorem wave_mass (d : HilbertBasis I ℂ (Space (Fin n))) :
    (∫⁻ y : Outcome n, ∑' i, mass (waveError n R Λ y (d i))) =
      ENNReal.ofReal (Real.pi^n) * filterCost hn hΛ hR d := by
  rw [filterCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← bobFactor_norm hΛ,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [mass,waveError,Pi.sub_apply,originalWave,filteredWave,
    dif_pos (scaled_marginal_positive hΛ hn hR),← smul_sub,smul_apply,norm_smul,mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _),sub_apply,norm_sub_rev]
  rfl

/-- Disturbance through the full discrete frame and all rotated flags.
The remaining πⁿ cancels against the sample measure. -/
theorem wave_integral (d : HilbertBasis I ℂ (Space (Fin n))) (L : Levels m →L[ℂ] Levels m)
    (U : J → ModeUnitary n) (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2)
    {δ : ℝ} (hf : filterCost hn hΛ hR d ≤ ENNReal.ofReal δ) :
    (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j (rotatedRow L (U j) (waveError n R Λ) r y))) ≤
      ENNReal.ofReal (Real.pi^n * frameConstant n L * δ) := by
  refine (integrated_frame d L U (waveError n R Λ) W hw).trans ?_
  rw [wave_mass hΛ hn hR d,frameConstant, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), mul_assoc,mul_left_comm]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hf)

end CVQKD.Discrete
