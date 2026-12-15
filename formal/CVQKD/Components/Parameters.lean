import CVQKD.Components.Definitions

/-! Literal finite scalar expressions from the v0.4 covariance formula.
Their interpretation as actual spectral parameters is a separate theorem. -/
noncomputable section
namespace CVQKD.Components
open CVQKD.Fock

def quantumA (Λ : ParameterMatrix) : ℝ := 2 * aliceVariance Λ - 1

def quantumB (Λ : ParameterMatrix) : ℝ := 2 * bobVariance Λ - 1

def correlationAmplitude (Λ : ParameterMatrix) : ℝ := 2 * ‖recordedCorrelation Λ‖

def spectralDiscriminant (Λ : ParameterMatrix) : ℝ :=
  Real.sqrt ((quantumA Λ + quantumB Λ) ^ 2 - 4 * correlationAmplitude Λ ^ 2)

/-- Unsorted first scalar parameter; this definition does not claim an eigenvalue. -/
def symplecticFirst (Λ : ParameterMatrix) : ℝ :=
  (spectralDiscriminant Λ + quantumA Λ - quantumB Λ) / 2

/-- Unsorted second scalar parameter; pure factors are permitted. -/
def symplecticSecond (Λ : ParameterMatrix) : ℝ :=
  (spectralDiscriminant Λ - quantumA Λ + quantumB Λ) / 2

/-- Bob-conditioned scalar parameter before its operator identification. -/
def symplecticConditional (Λ : ParameterMatrix) : ℝ :=
  quantumA Λ - correlationAmplitude Λ ^ 2 / (quantumB Λ + 1)

def thermalRatio (ν : ℝ) : ℝ := (ν - 1) / (ν + 1)

end CVQKD.Components
