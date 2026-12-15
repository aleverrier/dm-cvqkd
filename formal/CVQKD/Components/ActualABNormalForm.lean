import CVQKD.Components.SqueezedThermalCoefficients
import CVQKD.Components.ActualABKernel

/-! The actual full honest AB marginal equals the prescribed squeezed thermal
operator. Equality is obtained from every off-diagonal coherent matrix element. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass
  CVQKD.TraceClass.HermitianTC

theorem oneCopyAB_norm_sq_coordinates (α : Amplitudes (ABModes 1)) :
    ‖α‖ ^ 2 = ‖α (0,0)‖ ^ 2 + ‖α (0,1)‖ ^ 2 := by
  simpa only [twoModeAmplitude_eq] using twoModeAmplitude_norm_sq (α (0,0), α (0,1))

theorem actualABMarginal_eq_squeezedThermal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    actualABMarginal Λ = squeezedThermalOperator (unconditionalFirstRatio Λ)
      (unconditionalSecondRatio Λ) (unconditionalSqueezing Λ)
        (unconditionalSqueezing_norm_lt_one Λ hΛ) := by
  apply operator_injective
  apply operator_eq_of_opticalKernel_eq
  intro α β
  rw [actualABMarginal_kernel Λ hΛ]
  have hk := squeezedThermalOperator_kernel
    (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
    (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ)
    (unconditionalSqueezing_norm_lt_one Λ hΛ) (α (0,0), α (0,1)) (β (0,0), β (0,1))
  simp only [twoModeCoherent, twoModeAmplitude_eq] at hk
  rw [hk, squeezedThermalKernel, unconditional_squeezedCoeffC Λ hΛ,
    unconditional_squeezedCoeffA Λ hΛ, unconditional_squeezedCoeffB Λ hΛ,
    unconditional_squeezedCoeffZ Λ hΛ, actualABKernel, oneCopyAB_norm_sq_coordinates α,
    oneCopyAB_norm_sq_coordinates β]
  congr 2
  push_cast
  ring

theorem actualABMarginal_squeezedBasis_eigen (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : ℕ × ℕ) :
    operator (actualABMarginal Λ)
      (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis k)) =
      (twoModeThermalWeight (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ) k : ℂ) •
        squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis k) := by
  let S := squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ)
  rw [actualABMarginal_eq_squeezedThermal Λ hΛ, squeezedThermalOperator_apply]
  change S (operator (twoModeThermalOperator (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ))
    ((S : Space (ABModes 1) →L[ℂ] Space (ABModes 1)).adjoint (S (twoModeBasis k)))) = _
  rw [S.adjoint_eq_symm]
  change S (operator (twoModeThermalOperator (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ))
    (S.symm (S (twoModeBasis k)))) = _
  rw [S.symm_apply_apply,
    twoModeThermalOperator_eigen (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
      (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ), map_smul]

theorem spectralDiscriminant_normSq (Λ : ParameterMatrix) :
    Real.sqrt ((quantumA Λ + quantumB Λ) ^ 2 - 16 * Complex.normSq (recordedCorrelation Λ)) =
      spectralDiscriminant Λ := by
  rw [Complex.normSq_eq_norm_sq, spectralDiscriminant]
  congr 1
  unfold correlationAmplitude
  ring

local instance : MeasurableSpace (Occupation (ABModes 1)) := ⊤

/-- The exact independently frozen one-copy honest normal-form endpoint. -/
theorem actualABMarginal_twoMode_normalForm :
    ∀ (Λ : ParameterMatrix), (1 - Λ * Λ.conjTranspose).PosDef →
    let a := 2 * aliceVariance Λ - 1
    let b := 2 * bobVariance Λ - 1
    let c := recordedCorrelation Λ
    let Δ := Real.sqrt ((a + b) ^ 2 - 16 * Complex.normSq c)
    let ν₁ := (Δ + a - b) / 2
    let ν₂ := (Δ - a + b) / 2
    let r₁ := (ν₁ - 1) / (ν₁ + 1)
    let r₂ := (ν₂ - 1) / (ν₂ + 1)
    let z := 4 * conj c / ((a + b + Δ : ℝ) : ℂ)
    let s := Real.sqrt (1 - ‖z‖ ^ 2)
    let T := densityIntegral (fun d : Occupation (ABModes 1) =>
      ((1 - r₁) * (1 - r₂) * r₁ ^ (d (0,0)) * r₂ ^ (d (0,1))) •
        rankOneHermitian (occupationKet d)) Measure.count
    0 ≤ r₁ ∧ r₁ < 1 ∧ 0 ≤ r₂ ∧ r₂ < 1 ∧ ‖z‖ < 1 ∧
    ∃ S : Space (ABModes 1) ≃ₗᵢ[ℂ] Space (ABModes 1),
      (∀ α β : Amplitudes (ABModes 1),
        inner ℂ (opticalCoherent α) (S (opticalCoherent β)) =
          (s : ℂ) * Complex.exp
            (-((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 +
              z * conj (α (0,0)) * conj (α (0,1)) -
              conj z * β (0,0) * β (0,1) +
              (s : ℂ) * (conj (α (0,0)) * β (0,0) + conj (α (0,1)) * β (0,1)))) ∧
      actualABMarginal Λ = sandwichMap S.toLinearIsometry.toContinuousLinearMap T := by
  intro Λ hΛ
  dsimp only
  have hD := spectralDiscriminant_normSq Λ
  unfold quantumA quantumB at hD
  rw [hD]
  refine ⟨unconditionalFirstRatio_nonneg Λ hΛ, unconditionalFirstRatio_lt_one Λ hΛ,
    unconditionalSecondRatio_nonneg Λ hΛ, unconditionalSecondRatio_lt_one Λ hΛ,
    unconditionalSqueezing_norm_lt_one Λ hΛ,
    squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ), ?_, ?_⟩
  · intro α β
    rw [squeezing_opticalKernel]
    unfold squeezingKernel
    rw [oneCopyAB_norm_sq_coordinates α, oneCopyAB_norm_sq_coordinates β]
    unfold squeezingScale unconditionalSqueezing squeezingDenominator quantumA quantumB
    congr 2
    push_cast
    ring
  · have h := actualABMarginal_eq_squeezedThermal Λ hΛ
    rw [squeezedThermalOperator, twoModeThermalOperator_eq_occupationDiagonal
      (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
      (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ)] at h
    exact h

end CVQKD.Components
