import CVQKD.VirtualSymmetry.Definitions
import Mathlib.Probability.Distributions.Gamma

/-! Literal definitions for the whole-block energy milestone. These definitions
assert no spectral identity or output approximation. The old optical vectors,
physical photon projectors, accepted density and component data are unchanged. -/
noncomputable section
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne CVQKD.Purification
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry

/-- The actual observed squared-norm ball, with its boundary included. -/
def amplitudeBall (M : Type*) [Fintype M] (R : ℝ) : Set (Amplitudes M) :=
  {α | ‖α‖ ^ 2 ≤ R}

/-- The literal bounded-operator integral of ordinary optical coherent
projectors. Its integrability and effect properties are theorem obligations. -/
def ballEffect (M : Type*) [Fintype M] [DecidableEq M] (R : ℝ) :
    Space M →L[ℂ] Space M :=
  ∫ α in amplitudeBall M R,
    InnerProductSpace.rankOne ℂ (opticalCoherent α) (opticalCoherent α)
      ∂opticalMeasure M

/-- The pinned Gamma law uses shape `m+L` and rate one. In particular the
first degree discarded by the inclusive cutoff `K` is `K+1`. -/
def photonBallTail (m L : ℕ) (R : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure (m + L) 1) R

/-- The complete record density for an arbitrary measurable acceptance
weight, against ordinary real/imaginary Lebesgue volume. Its indicator case
will be identified with the existing recorded `acceptedDensity`. -/
def weightedDensity (M : Type*) [Fintype M] [DecidableEq M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : Amplitudes M → ℝ) (ρ : HermitianTC (EveSpace (Occupation M) E))
    (α : Amplitudes M) : HermitianTC E :=
  (a α * (Real.pi ^ Fintype.card M)⁻¹) •
    sandwichMap (eveBra (opticalCoherent α)) ρ

/-- A mathematical sandwich by the established photon cutoff tensored with
the identity on Eve; no extra physical measurement is introduced. -/
def photonTruncate {M : Type*} [Fintype M] [DecidableEq M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : ℕ) (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    HermitianTC (EveSpace (Occupation M) E) :=
  sandwichMap (evePhotonCutoff K) ρ

/-- Only a pointwise ball bound, with no invariance condition. -/
def AcceptanceBallBound (M : Type*) [Fintype M]
    (R : ℝ) (a : Amplitudes M → ℝ) : Prop :=
  ∀ α, 0 ≤ a α ∧ a α ≤ (amplitudeBall M R).indicator (fun _ => (1 : ℝ)) α

/-- The exact same full-witness/reference conclusion as the checked cutoff
theorem, with the accepted-output energy error added once, outside c_dF. -/
def ArbitraryInputConclusion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (n K : ℕ) (η δ b R : ℝ) (A : Set (Records n))
    (s : CVQKD.Fock.ParameterMatrix → ℝ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) : Prop :=
  ∃ (W : Records n → HermitianTC E)
      (σPrime : CVQKD.Fock.ParameterMatrix → HermitianTC E),
    Integrable W (recordMeasure n) ∧
    (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
    (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
    Integrable (fun z => ‖acceptedDensity n A ρ z - W z‖) (recordMeasure n) ∧
    (∫ z, ‖acceptedDensity n A ρ z - W z‖ ∂recordMeasure n) ≤
      photonBallTail (2 * n) (K + 1) R +
        2 * Real.sqrt (photonBallTail (2 * n) (K + 1) R) +
        2 * Real.sqrt (deFinettiCoefficient n K η * δ) ∧
    AEStronglyMeasurable σPrime (CVQKD.Operator.normalizedMeasure n η) ∧
    (∀ᵐ Λ ∂CVQKD.Operator.normalizedMeasure n η,
      Positive (σPrime Λ) ∧ realTrace (σPrime Λ) = 1) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)),
      Integrable (fun Λ => gaussianDensity n (s Λ) y • σPrime Λ)
        (CVQKD.Operator.normalizedMeasure n η)) ∧
    Integrable (mixedReference n η s σPrime) (volume : Measure (Outcome n)) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)), Positive (mixedReference n η s σPrime y)) ∧
    (∫ y, realTrace (mixedReference n η s σPrime y) ∂(volume : Measure (Outcome n))) = 1 ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => W (x,y)) volume) ≤
        (deFinettiCoefficient n K η * (2 : ℝ) ^ b) •
          operator (mixedReference n η s σPrime y))

end CVQKD.Energy
