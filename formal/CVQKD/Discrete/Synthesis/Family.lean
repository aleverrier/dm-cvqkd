import CVQKD.Discrete.Synthesis.Contraction
import CVQKD.Discrete.Radial.Endpoint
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

variable {K q : ℕ} {η : ℝ}

abbrev ArrayCoeff (K q : ℕ) := Fin (K+1) × Fin q → ParameterMatrix → ℂ

def radialEnergy (g : ArrayCoeff K q) (Λ : ParameterMatrix) := ∑ i, ‖g i Λ‖^2

def radialAmplitude (g : ArrayCoeff K q) (Λ : ParameterMatrix) : ℂ :=
  radialSize (fun i => g i Λ)

def radialOperator (n : ℕ) (g : ArrayCoeff K q) (Λ : ParameterMatrix) :=
  radialContraction (pairShift n) (fun i => g i Λ)

def copyPiece (n : ℕ) (η : ℝ) (g : ArrayCoeff K q) (S : Set ParameterMatrix) :=
  ∑ i, copyUnit n i.1 i.2 (physicalEveEquiv n (piece n η (g i) S))

theorem radialAmplitude_sq (g : ArrayCoeff K q) (Λ : ParameterMatrix) :
    ‖radialAmplitude g Λ‖^2 = radialEnergy g Λ := by
  rw [radialAmplitude,Complex.norm_real,Real.norm_eq_abs,sq_abs,radialSize_sq]
  rfl

theorem radialOperator_bound (hn : 0 < n) (g : ArrayCoeff K q) (Λ : ParameterMatrix) :
    ‖radialOperator n g Λ‖ ≤ 1 :=
  (radialContraction_spec _ (pairShift_isometry hn) _).1

structure RadialExpansion (n : ℕ) (η : ℝ) (g : ArrayCoeff K q) (ψ : Joint n (CanonicalCopy n)) : Prop where
  first : ∀ i, Integrable (g i) (truncatedMeasure n η)
  second : ∀ i, Integrable (fun Λ => ‖g i Λ‖^2) (truncatedMeasure n η)
  cost : (∫ Λ, radialEnergy g Λ ∂truncatedMeasure n η) ≤
    1 / (q * (1 - errorBound n (K+q-1) η))
  full : copyPiece n η g Set.univ = ψ

variable {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

theorem RadialExpansion.operator (h : RadialExpansion n η g ψ) :
    AEStronglyMeasurable (radialOperator n g) (truncatedMeasure n η) :=
  radialContraction_measurable _ (fun Λ i => g i Λ) (fun i => (h.first i).aestronglyMeasurable)

theorem RadialExpansion.energy (h : RadialExpansion n η g ψ) :
    Integrable (radialEnergy g) (truncatedMeasure n η) :=
  integrable_finsetSum _ fun i _ => h.second i

theorem RadialExpansion.amplitude (h : RadialExpansion n η g ψ) (h1 : η < 1) :
    Integrable (radialAmplitude g) (truncatedMeasure n η) := by
  have := isFiniteMeasure_truncatedMeasure n h1
  have hm : AEStronglyMeasurable (radialAmplitude g) (truncatedMeasure n η) :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
      h.energy.aestronglyMeasurable
  have hp : MemLp (radialAmplitude g) 2 (truncatedMeasure n η) := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    simp_rw [radialAmplitude_sq]
    exact h.energy
  exact hp.integrable (by norm_num)

end CVQKD.Discrete
