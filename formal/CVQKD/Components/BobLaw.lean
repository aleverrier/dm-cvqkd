import CVQKD.Components.ClassicalLaw
import CVQKD.Components.ClassicalGaussian
import CVQKD.VirtualSymmetry.CanonicalComparisonBase

/-! Actual Bob-only marginal and normalized conditional Eve operators. Alice
is integrated out before conditioning; no acceptance probability is divided out. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem componentDensity_bobFiber_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    Integrable (fun x => componentDensity n Set.univ Λ (x,y)) volume := by
  apply integrable_of_positive_trace
  · simp only [componentDensity, acceptedDensity, Set.indicator_univ]
    apply Continuous.aestronglyMeasurable
    exact (continuous_rawDensity n (componentInput n Λ)).comp
      (continuous_id.prodMk (continuous_const (y := y)))
  · exact Filter.Eventually.of_forall (fun x => componentDensity_positive n Set.univ Λ (x,y))
  · exact (integrable_classicalDensity_fiber n Λ hΛ y).congr
      (Filter.Eventually.of_forall (fun x =>
        (componentDensity_trace_eq_classicalDensity n hn Λ hΛ (x,y)).symm))

theorem bobDensity_positive (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    Positive (bobDensity n Λ y) :=
  densityIntegral_positive (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Filter.Eventually.of_forall (fun x => componentDensity_positive n Set.univ Λ (x,y)))

/-- The actual recorded Bob law, pointwise for every outcome and every full
component in the original open matrix ball. -/
theorem bobDensity_trace (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    realTrace (bobDensity n Λ y) = gaussianDensity n (bobVariance Λ) y := by
  rw [bobDensity, densityIntegral_trace (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Filter.Eventually.of_forall (fun x => componentDensity_positive n Set.univ Λ (x,y)))]
  simp_rw [componentDensity_trace_eq_classicalDensity n hn Λ hΛ]
  exact integral_classicalDensity_fiber n Λ hΛ y

theorem bobDensity_trace_prod (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    realTrace (bobDensity n Λ y) =
      ∏ r : Fin n, scalarGaussianDensity (bobVariance Λ) (y r) := by
  rw [bobDensity_trace n hn Λ hΛ, gaussianDensity_eq_prod]

/-- The actual normalized Eve state conditioned on Bob alone. The input is
unrestricted by acceptance, and the positive outcome density is proved below. -/
def bobConditional (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) :
    HermitianTC (CanonicalCopy n) :=
  (gaussianDensity n (bobVariance Λ) y)⁻¹ • bobDensity n Λ y

theorem bobConditional_positive (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    Positive (bobConditional n Λ y) :=
  (bobDensity_positive n hn Λ hΛ y).smul (inv_nonneg.mpr
    (gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y))

theorem bobConditional_trace (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    realTrace (bobConditional n Λ y) = 1 := by
  rw [bobConditional, map_smul, bobDensity_trace n hn Λ hΛ, smul_eq_mul, inv_mul_cancel₀]
  exact (gaussianDensity_strictPositive n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y).ne'

theorem bobDensity_eq_density_smul_conditional (n : ℕ) (_hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    bobDensity n Λ y = gaussianDensity n (bobVariance Λ) y • bobConditional n Λ y := by
  rw [bobConditional, smul_smul, mul_inv_cancel₀, one_smul]
  exact (gaussianDensity_strictPositive n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y).ne'

end CVQKD.Components
