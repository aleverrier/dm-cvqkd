import CVQKD.Purification.FullCopyTensor
import CVQKD.Purification.PhysicalRecovery
import CVQKD.Heterodyne.Density
import CVQKD.VirtualSymmetry.GaussianLaw
import CVQKD.TraceClass.PositiveIntegral

/-! Literal data and endpoint for cutoff-input virtual symmetry. These
definitions make no proof claim. Component certificates are the intentional
analytic hypotheses; optical covariance, compression and recovery identities
are absent from the assumptions and must be proved by the reduction. -/
noncomputable section
open scoped BigOperators ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification
  CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

abbrev Records (n : ℕ) := Outcome n × Outcome n
abbrev CanonicalCopy (n : ℕ) := Space (ABModes n)

def recordMeasure (n : ℕ) : Measure (Records n) :=
  (volume : Measure (Outcome n)).prod volume

def deFinettiCoefficient (n K : ℕ) (η : ℝ) : ℝ :=
  normalizingMass n η / (1 - errorBound n K η)

/-- The unchanged FULL normalized SU(2,2) family, merely regrouped as
AB tensor its full canonical copy; no photon projection occurs here. -/
def componentInput (n : ℕ) (Λ : ParameterMatrix) :
    HermitianTC (EveSpace (Occupation (ABModes n)) (CanonicalCopy n)) :=
  physicalToEve n (rankOneHermitian (normalizedCoherent n Λ))

def componentDensity (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix) :
    Records n → HermitianTC (CanonicalCopy n) := acceptedDensity n A (componentInput n Λ)

def AcceptanceInvariant (n : ℕ) (A : Set (Records n)) : Prop :=
  ∀ (U : ModeUnitary n) (z : Records n), recordAction n U z ∈ A ↔ z ∈ A

/-- Explicit intentional component-certificate data. Joint integrability
means scalar trace-norm integrability plus its strong measurability, never
an unproved Banach-valued integral. With joint measurability and positivity,
the stated per-component mass bound implies this joint integrability on the
probability parameter domain; recording it explicitly makes every fiber
integral in the hypothesis unambiguous almost everywhere. -/
structure ComponentCertificates (n : ℕ) (η : ℝ) (A : Set (Records n)) (δ b : ℝ) where
  witness : ParameterMatrix → Records n → HermitianTC (CanonicalCopy n)
  reference : ParameterMatrix → HermitianTC (CanonicalCopy n)
  width : ParameterMatrix → ℝ
  witness_integrable : Integrable (fun p => witness p.1 p.2)
    ((normalizedMeasure n η).prod (recordMeasure n))
  witness_positive : ∀ᵐ p ∂(normalizedMeasure n η).prod (recordMeasure n), Positive (witness p.1 p.2)
  witness_mass : ∀ᵐ Λ ∂normalizedMeasure n η,
    (∫ z, realTrace (witness Λ z) ∂recordMeasure n) ≤ 1
  reference_measurable : AEStronglyMeasurable reference (normalizedMeasure n η)
  reference_positive : ∀ᵐ Λ ∂normalizedMeasure n η, Positive (reference Λ)
  reference_trace : ∀ᵐ Λ ∂normalizedMeasure n η, realTrace (reference Λ) = 1
  width_measurable : Measurable width
  width_positive : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < width Λ
  component_error : ∀ᵐ Λ ∂normalizedMeasure n η,
    (∫ z, ‖componentDensity n A Λ z - witness Λ z‖ ∂recordMeasure n) ≤ δ
  component_domination : ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
    operator (densityIntegral (fun x => witness Λ (x,y)) volume) ≤
      ((2 : ℝ) ^ b * gaussianDensity n (width Λ) y) • operator (reference Λ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def mixedReference (n : ℕ) (η : ℝ) (s : ParameterMatrix → ℝ)
    (σ : ParameterMatrix → HermitianTC E) (y : Outcome n) : HermitianTC E :=
  densityIntegral (fun Λ => gaussianDensity n (s Λ) y • σ Λ) (normalizedMeasure n η)

/-- Complete requested conclusion for the ACTUAL unrotated accepted data.
The full XY witness remains subnormalized. Reference fibers are asserted
integrable almost everywhere; no uniform lower bound on the Gaussian width
or division by any probability is used in the statement. -/
def CutoffReductionConclusion (n K : ℕ) (η δ b : ℝ) (A : Set (Records n))
    (s : ParameterMatrix → ℝ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) : Prop :=
  ∃ (W : Records n → HermitianTC E) (σPrime : ParameterMatrix → HermitianTC E),
    Integrable W (recordMeasure n) ∧
    (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
    (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
    Integrable (fun z => ‖acceptedDensity n A ρ z - W z‖) (recordMeasure n) ∧
    (∫ z, ‖acceptedDensity n A ρ z - W z‖ ∂recordMeasure n) ≤
      2 * Real.sqrt (deFinettiCoefficient n K η * δ) ∧
    AEStronglyMeasurable σPrime (normalizedMeasure n η) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, Positive (σPrime Λ) ∧ realTrace (σPrime Λ) = 1) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)),
      Integrable (fun Λ => gaussianDensity n (s Λ) y • σPrime Λ) (normalizedMeasure n η)) ∧
    Integrable (mixedReference n η s σPrime) (volume : Measure (Outcome n)) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (mixedReference n η s σPrime y)) ∧
    (∫ y, realTrace (mixedReference n η s σPrime y) ∂(volume : Measure (Outcome n))) = 1 ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => W (x,y)) volume) ≤
        (deFinettiCoefficient n K η * (2 : ℝ) ^ b) • operator (mixedReference n η s σPrime y))

end CVQKD.VirtualSymmetry
