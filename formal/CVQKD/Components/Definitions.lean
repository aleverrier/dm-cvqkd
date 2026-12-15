import CVQKD.VirtualSymmetry.Definitions
import CVQKD.Heterodyne.Coherent

/-! Literal data for the actual Gaussian component calculation. These definitions
do not assert a Gaussian law, a thermal spectrum, or certificate existence. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- The quadratic optical bra evaluation in the original two physical banks. -/
def opticalCoupling (n : ℕ) (Λ : ParameterMatrix)
    (α : Amplitudes (PhysicalModes n)) : ℂ :=
  ∑ r : Fin n, ∑ i : Fin 2, ∑ j : Fin 2,
    Λ i j * conj (α (Sum.inl (r,i))) * conj (α (Sum.inr (r,j)))

/-- Candidate scalar value of the actual full optical overlap. -/
def opticalGaussianAmplitude (n : ℕ) (Λ : ParameterMatrix)
    (α : Amplitudes (PhysicalModes n)) : ℂ :=
  (coherentPrefactor n Λ : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) *
    Complex.exp (opticalCoupling n Λ α)

/-- The original full coherent ket after the existing AB/copy regrouping. -/
def componentVector (n : ℕ) (Λ : ParameterMatrix) :=
  physicalEveEquiv n (normalizedCoherent n Λ)

/-- Actual unnormalized Eve vector after measuring BOTH honest records.
This is not the Eve state conditioned on Bob alone. -/
def retainedVector (n : ℕ) (Λ : ParameterMatrix) (z : Records n) : CanonicalCopy n :=
  eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (componentVector n Λ)

/-- Actual unrestricted Bob/Eve density, integrating Alice but retaining Eve. -/
def bobDensity (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) :
    HermitianTC (CanonicalCopy n) :=
  densityIntegral (fun x => componentDensity n Set.univ Λ (x,y)) volume

/-- Actual unrestricted Eve marginal, using the genuine density integral. -/
def eveMarginal (n : ℕ) (Λ : ParameterMatrix) : HermitianTC (CanonicalCopy n) :=
  densityIntegral (bobDensity n Λ) volume

/-- Finite matrix expressions; identification with actual moments is a theorem
to be proved, not part of these definitions. -/
def leftCovariance (Λ : ParameterMatrix) : ParameterMatrix :=
  (1 - Λ * Λ.conjTranspose)⁻¹

def rightCovariance (Λ : ParameterMatrix) : ParameterMatrix :=
  (1 - Λ.conjTranspose * Λ)⁻¹

def crossCovariance (Λ : ParameterMatrix) : ParameterMatrix := leftCovariance Λ * Λ

def aliceVariance (Λ : ParameterMatrix) : ℝ := (leftCovariance Λ 0 0).re

def bobVariance (Λ : ParameterMatrix) : ℝ := (rightCovariance Λ 0 0).re

/-- Convention fixed by the empirical X-dagger-Y, namely E[conj(X)Y]. -/
def recordedCorrelation (Λ : ParameterMatrix) : ℂ := conj (crossCovariance Λ 0 0)

end CVQKD.Components
