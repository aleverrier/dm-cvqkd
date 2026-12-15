import CVQKD.Discrete.Synthesis.Family
import CVQKD.Discrete.Synthesis.Weight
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

theorem duplicate_coefficients (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) {ψ : PhysicalSpace n}
    (hψ : ψ ∈ pairCutoff n K) :
    ∃ b : ParameterMatrix → ℂ, Integrable b (truncatedMeasure n η) ∧
      Integrable (fun Λ => ‖b Λ‖^2) (truncatedMeasure n η) ∧
      (∫ Λ, ‖b Λ‖^2 ∂truncatedMeasure n η) ≤
        (q:ℝ)⁻¹^2 * (‖ψ‖^2 / (1 - errorBound n K η)) ∧
      piece n η b Set.univ = (q:ℂ)⁻¹ • ψ := by
  obtain ⟨v,hv,he⟩ := solve_cutoff hn h0 h1 herr hψ
  let b := fun Λ => (q:ℂ)⁻¹ * expansionCoeff v Λ
  have hw (Λ : ParameterMatrix) : ‖b Λ‖^2 = (q:ℝ)⁻¹^2 * ‖expansionCoeff v Λ‖^2 := by
    simp [b,mul_pow]
  have hi : Integrable (fun Λ => ‖expansionCoeff v Λ‖^2) (truncatedMeasure n η) :=
    ((finiteEnergyOperatorDomination n hn K h0 h1).2 v).1
  refine ⟨b,(coeff_integrable hn h1 v).const_mul _,?_,?_,?_⟩
  · simp_rw [hw]
    exact hi.const_mul _
  · simp_rw [hw]
    rw [integral_const_mul,← he]
    exact mul_le_mul_of_nonneg_left (scaled_coefficients hn h0 h1 herr hv) (sq_nonneg _)
  · simp only [piece,setIntegral_univ,b,mul_smul,integral_smul]
    rw [← he,truncatedOperator,ContinuousLinearMap.integral_apply
      (integrable_coherentRankOne n (by omega) h1)]
    simp only [expansionCoeff,coherentRankOne,InnerProductSpace.rankOne_apply]

end CVQKD.Discrete
