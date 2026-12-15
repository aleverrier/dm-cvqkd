import CVQKD.Components.ClassicalDefinitions
import CVQKD.Components.ParameterBounds
import Mathlib.MeasureTheory.Group.Integral

/-! Normalization and literal coordinate products for the proposed classical
density. The actual occupation-space density identity is proved separately. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry

def scalarGaussianDensity (s : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * s)⁻¹ * Real.exp (-‖z‖ ^ 2 / s)

theorem gaussianDensity_eq_prod (n : ℕ) (s : ℝ) (y : Outcome n) :
    gaussianDensity n s y = ∏ r : Fin n, scalarGaussianDensity s (y r) := by
  simp only [gaussianDensity, scalarGaussianDensity, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

theorem gaussianDensity_strictPositive (n : ℕ) {s : ℝ} (hs : 0 < s) (y : Outcome n) :
    0 < gaussianDensity n s y := by
  unfold gaussianDensity
  positivity

theorem classicalDensity_eq_prod (n : ℕ) (Λ : ParameterMatrix) (z : Records n) :
    classicalDensity n Λ z = ∏ r : Fin n,
      (scalarGaussianDensity (bobVariance Λ) (z.2 r) *
        scalarGaussianDensity (schurVariance Λ)
          (z.1 r - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * z.2 r)) := by
  rw [classicalDensity, gaussianDensity_eq_prod, gaussianDensity_eq_prod,
    ← Finset.prod_mul_distrib]
  rfl

theorem classicalDensity_positive (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (z : Records n) :
    0 < classicalDensity n Λ z :=
  mul_pos (gaussianDensity_strictPositive n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) z.2)
    (gaussianDensity_strictPositive n (schurVariance_pos Λ hΛ) _)

theorem integrable_classicalDensity_fiber (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    Integrable (fun x => classicalDensity n Λ (x,y)) volume := by
  exact ((integrable_gaussianDensity n (schurVariance_pos Λ hΛ)).comp_sub_right
    ((conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) • y)).const_mul
      (gaussianDensity n (bobVariance Λ) y)

theorem integral_classicalDensity_fiber (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    (∫ x, classicalDensity n Λ (x,y) ∂volume) = gaussianDensity n (bobVariance Λ) y := by
  simp only [classicalDensity, integral_const_mul, integral_sub_right_eq_self]
  rw [integral_gaussianDensity n (show 0 < schurVariance Λ from schurVariance_pos Λ hΛ), mul_one]

end CVQKD.Components
