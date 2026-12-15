import CVQKD.Discrete.Covariance.Geometric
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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

def honestSlice (Λ : ParameterMatrix) (y : Outcome 1) (k : ℕ × ℕ) :=
  eveCoordinate (unconditionalEveColumn Λ k) (normalizedOneCopyBobVector Λ y)

theorem slice_conditional (Λ : ParameterMatrix) (y : Outcome 1) (k : ℕ × ℕ) (j : ℕ) :
    ‖inner ℂ (oneCopyEveColumn Λ y j) (unconditionalEveColumn Λ k)‖^2 =
    ‖inner ℂ (displacement (conditionalDisplacement Λ y) (oneModeBasis j))
      (honestSlice Λ y k)‖^2 := by
  rw [norm_inner_symm,oneCopyEveColumn,inner_eveBra]
  rfl

theorem retained_twoMode (Λ : ParameterMatrix) (z : ℂ) (y : Outcome 1) :
    retainedVector 1 Λ (oneModeAmplitude z,y) =
      eveBra (twoModeCoherent (z,conj (y 0))) (componentVector 1 Λ) := by
  have hc : conjugateOneCopyOutcome y = oneModeAmplitude (conj (y 0)) := by
    exact (oneModeAmplitude_eq (conjugateOneCopyOutcome y)).symm
  rw [retainedVector,recordAmplitude_one_eq_pack,hc]
  rfl

def squeezedColumn (Λ : ParameterMatrix) (k : ℕ × ℕ) :=
  squeezingMap (unconditionalSqueezing Λ) (twoModeBasis k)

include hΛ in
theorem slice_optical (y : Outcome 1) (z : ℂ) (k : ℕ × ℕ) :
    gaussianDensity 1 (bobVariance Λ) y *
      ‖inner ℂ (oneModeCoherent z) (honestSlice Λ y k)‖^2 =
    Real.pi⁻¹ * (unconditionalWeight Λ k)^2 *
      ‖inner ℂ (squeezedColumn Λ k) (twoModeCoherent (z,conj (y 0)))‖^2 := by
  rw [honestSlice, ← inner_eveBra, normalizedOneCopyBobVector, map_smul,
    oneModeCoherent,oneCopyBobVector_aliceBra,retained_twoMode,inner_smul_right,
    norm_mul,mul_pow,bobNormalization_coefficient_sq Λ hΛ]
  have hs : operator (actualABMarginal Λ) (squeezedColumn Λ k) =
      (unconditionalWeight Λ k:ℂ) • squeezedColumn Λ k :=
    actualABMarginal_squeezedBasis_eigen Λ hΛ k
  rw [unconditionalEveColumn,← pureHonestMarginal_inner]
  change _ * (_ * ‖inner ℂ _ (operator (actualABMarginal Λ) (squeezedColumn Λ k))‖^2) = _
  rw [hs,inner_smul_right,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    norm_inner_symm (twoModeCoherent _)]
  have hp := gaussianDensity_strictPositive 1
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  field_simp

end CVQKD.Discrete
