import CVQKD.Components.Definitions

/-! Explicit scalar expressions for evaluating the actual retained density.
None of these definitions asserts an output-distribution identity. -/
noncomputable section
open scoped ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry

def evePairGap (Λ : ParameterMatrix) : ℝ := 1 - ‖Λ 1 1‖ ^ 2

def alicePrecision (Λ : ParameterMatrix) : ℝ := 1 - ‖Λ 0 1‖ ^ 2 / evePairGap Λ

def bobPrecision (Λ : ParameterMatrix) : ℝ := 1 - ‖Λ 1 0‖ ^ 2 / evePairGap Λ

def precisionCorrelation (Λ : ParameterMatrix) : ℂ :=
  Λ 0 0 + Λ 0 1 * conj (Λ 1 1) * Λ 1 0 / (evePairGap Λ : ℂ)

def precisionDeterminant (Λ : ParameterMatrix) : ℝ :=
  normalizingDeterminant Λ / evePairGap Λ

def schurVariance (Λ : ParameterMatrix) : ℝ :=
  aliceVariance Λ - ‖recordedCorrelation Λ‖ ^ 2 / bobVariance Λ

/-- Gaussian factorization in the exact recorded convention. Its identification
with the trace of componentDensity is a theorem to be proved. -/
def classicalDensity (n : ℕ) (Λ : ParameterMatrix) (z : Records n) : ℝ :=
  gaussianDensity n (bobVariance Λ) z.2 *
    gaussianDensity n (schurVariance Λ)
      (z.1 - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) • z.2)

end CVQKD.Components
