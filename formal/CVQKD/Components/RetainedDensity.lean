import CVQKD.Components.Definitions
import CVQKD.VirtualSymmetry.CanonicalComparisonBase

/-! Identification with the unchanged accepted density after actual optical
measurement. The pure Eve vector here conditions on BOTH records; integrating
Alice is required before any Bob-conditioned spectral calculation. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem componentInput_eq_rankOne (n : ℕ) (Λ : ParameterMatrix) :
    componentInput n Λ = rankOneHermitian (componentVector n Λ) := by
  exact sandwichMap_rankOneHermitian
    (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap (normalizedCoherent n Λ)

theorem rawDensity_componentInput (n : ℕ) (Λ : ParameterMatrix) (z : Records n) :
    rawDensity n (componentInput n Λ) z =
      ((Real.pi ^ (2 * n))⁻¹ : ℝ) • rankOneHermitian (retainedVector n Λ z) := by
  rw [rawDensity, componentInput_eq_rankOne, sandwichMap_rankOneHermitian]
  rfl

theorem componentDensity_eq_retainedVector (n : ℕ) (Λ : ParameterMatrix)
    (A : Set (Records n)) (z : Records n) :
    componentDensity n A Λ z =
      A.indicator (fun w => ((Real.pi ^ (2 * n))⁻¹ : ℝ) •
        rankOneHermitian (retainedVector n Λ w)) z := by
  change A.indicator (rawDensity n (componentInput n Λ)) z = _
  congr 1
  funext w
  exact rawDensity_componentInput n Λ w

theorem componentDensity_univ_trace (n : ℕ) (Λ : ParameterMatrix) (z : Records n) :
    realTrace (componentDensity n Set.univ Λ z) =
      ((Real.pi ^ (2 * n))⁻¹ : ℝ) * ‖retainedVector n Λ z‖ ^ 2 := by
  rw [componentDensity_eq_retainedVector]
  simp only [Set.indicator_univ, map_smul, rankOneHermitian_trace, smul_eq_mul]

theorem componentDensity_univ_integral_trace (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (∫ z, realTrace (componentDensity n Set.univ Λ z) ∂recordMeasure n) = 1 := by
  simp only [componentDensity, acceptedDensity, Set.indicator_univ, recordMeasure]
  rw [integral_rawDensity_trace n (componentInput_positive n Λ),
    componentInput_trace, normalizedCoherent_norm n hn Λ hΛ, one_pow]

end CVQKD.Components
