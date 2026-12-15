import CVQKD.Components.ParameterBounds
import CVQKD.Parallel.Probability.ConfidenceCore
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Literal scalar confidence construction for the actual recorded convention.
This file does not assert Gaussian tail laws or a component certificate. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Set
namespace CVQKD.Parallel.Probability
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Components

/-- The four empirical Gram coordinates, in the manuscript's fixed order. -/
def empiricalGram (n : ℕ) (z : Records n) : Fin 4 → ℝ :=
  ![‖z.1‖ ^ 2 / (n : ℝ), ‖z.2‖ ^ 2 / (n : ℝ),
    (∑ i : Fin n, conj (z.1 i) * z.2 i).re / (n : ℝ),
    (∑ i : Fin n, conj (z.1 i) * z.2 i).im / (n : ℝ)]

/-- Actual covariance parameters; the correlation is E[conj X * Y]. -/
def componentParameters (Λ : ParameterMatrix) : Fin 4 → ℝ :=
  ![aliceVariance Λ, bobVariance Λ,
    (recordedCorrelation Λ).re, (recordedCorrelation Λ).im]

def gramAcceptance (n : ℕ) (lo hi : Fin 4 → ℝ) : Set (Records n) :=
  empiricalGram n ⁻¹' Set.Icc lo hi

/-- Each empirical coordinate is continuous even at n=0 under Lean's total
division convention; the probability endpoints require n>0 separately. -/
theorem continuous_empiricalGram (n : ℕ) : Continuous (empiricalGram n) := by
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [empiricalGram] <;> fun_prop

theorem measurableSet_gramAcceptance (n : ℕ) (lo hi : Fin 4 → ℝ) :
    MeasurableSet (gramAcceptance n lo hi) :=
  (isClosed_Icc.preimage (continuous_empiricalGram n)).measurableSet

theorem componentParameters_mem_physical (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    componentParameters Λ ∈ physicalParameters := by
  refine ⟨aliceVariance_one_le Λ hΛ, bobVariance_one_le Λ hΛ, ?_⟩
  have h := correlationAmplitude_sq_le Λ hΛ
  simp only [correlationAmplitude, quantumA, quantumB, Complex.sq_norm,
    Complex.normSq_apply, mul_pow] at h
  change 4 * ((recordedCorrelation Λ).re ^ 2 + (recordedCorrelation Λ).im ^ 2) ≤
    (2 * aliceVariance Λ - 1) * (2 * bobVariance Λ - 1) - 1 -
      |2 * aliceVariance Λ - 2 * bobVariance Λ|
  convert h using 1 <;> ring_nf

/-- Outside the region, acceptance forces one of the twelve strict bad events.
This is purely deterministic and assumes no independence or tail estimate. -/
theorem acceptance_forces_bad_band (n : ℕ) (u : ℝ) (lo hi g : Fin 4 → ℝ)
    (hg : g ∈ physicalParameters) (hout : g ∉ confidenceSet n u lo hi)
    (z : Records n) (hz : z ∈ gramAcceptance n lo hi) :
    ∃ j : Fin 6,
      sixForm j (empiricalGram n z) < kappaMinus n u * sixForm j g ∨
      kappaPlus n u * sixForm j g < sixForm j (empiricalGram n z) := by
  by_contra h
  push Not at h
  apply hout
  exact ⟨hg, empiricalGram n z, hz, h⟩

end CVQKD.Parallel.Probability
