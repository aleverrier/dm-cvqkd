import CVQKD.Resolution.FiniteResolution
import CVQKD.Resolution.CutoffNorm
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Literal objects for the finite-energy operator-domination task. These
definitions assert no positivity, integrability, trace, or domination theorem.
The reference uses the full normalized coherent vector throughout. -/

noncomputable section
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

/-- Exactly AA† ≤ ηI, expressed without an entrywise matrix order. -/
def truncatedDomain (η : ℝ) : Set ParameterMatrix :=
  {A | ((η : ℂ) • (1 : ParameterMatrix) - A * A.conjTranspose).PosSemidef}

/-- The original invariant measure restricted to the literal truncated domain. -/
def truncatedMeasure (n : ℕ) (η : ℝ) : Measure ParameterMatrix :=
  (manuscriptMeasure n).restrict (truncatedDomain η)

/-- Rank one of the original FULL coherent vector; no finite projection occurs. -/
def coherentRankOne (n : ℕ) (A : ParameterMatrix) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  InnerProductSpace.rankOne ℂ (normalizedCoherent n A) (normalizedCoherent n A)

/-- The finite-parameter-domain Bochner integral in the bounded operators.
Its integrability is a theorem obligation, not assumed by this definition. -/
def truncatedOperator (n : ℕ) (η : ℝ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  ∫ A, coherentRankOne n A ∂truncatedMeasure n η

/-- The literal proposed trace, with the unchanged coefficient a_n/12. -/
def normalizingMass (n : ℕ) (η : ℝ) : ℝ :=
  CVQKD.Gaussian.aN n / 12 * (η / (1 - η)) ^ 4

/-- The existing exact scalar-tail error, including its actual beta integral. -/
def errorBound (n K : ℕ) (η : ℝ) : ℝ :=
  CVQKD.Gaussian.Bnk n K * (1 - CVQKD.Gaussian.regularizedBeta n K η)

/-- Probability normalization is a subsequent theorem for n≥4 and 0<η<1. -/
def normalizedMeasure (n : ℕ) (η : ℝ) : Measure ParameterMatrix :=
  (ENNReal.ofReal (normalizingMass n η))⁻¹ • truncatedMeasure n η

/-- The normalized full coherent mixture; no cutoff-dependent family is used. -/
def normalizedOperator (n : ℕ) (η : ℝ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  (normalizingMass n η)⁻¹ • truncatedOperator n η

/-- Compression to the existing actual pair-generated sector. -/
def sectorCompression (n k : ℕ) (η : ℝ) : pairSector n k →L[ℂ] pairSector n k :=
  (pairSector n k).orthogonalProjectionOnto ∘L truncatedOperator n η ∘L
    (pairSector n k).subtypeL

/-- Finite-dimensional defect only; no global omitted trace-class operator. -/
def sectorDefect (n k : ℕ) (η : ℝ) : pairSector n k →L[ℂ] pairSector n k :=
  1 - sectorCompression n k η

end CVQKD.Operator
