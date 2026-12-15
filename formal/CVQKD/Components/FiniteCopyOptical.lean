import CVQKD.Components.FiniteCopyCoordinates
import CVQKD.Components.FiniteCopyBobNormalization
import CVQKD.Components.OneCopyConditional

/-! Optical coefficient products and the exact positive Bob normalization.
All products refer to comparison components and retain the conjugated record. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem recordCopy_norm_sq (n : ℕ) (x : Outcome n) (i : Fin n) :
    ‖recordCopy n x i‖ ^ 2 = ‖x i‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique, recordCopy_apply]

theorem outcomeOccupationWeight_product (n : ℕ) (d : Occupation (Fin n)) :
    occupationWeight d = ∏ i, occupationWeight (outcomeOccupationCopies n d i) := by
  simp only [occupationWeight, occupationFactorial_prod, Nat.cast_prod, Fintype.prod_unique,
    outcomeOccupationCopies_apply]
  exact Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _)

theorem opticalNormalization_product (n : ℕ) (x : Outcome n) :
    (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) =
      ∏ i, (Real.exp (-‖recordCopy n x i‖ ^ 2 / 2) : ℂ) := by
  simp_rw [recordCopy_norm_sq]
  simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_neg_distrib,
    Finset.sum_div, Real.exp_sum, Complex.ofReal_prod]

theorem opticalCoeff_record_product (n : ℕ) (x : Outcome n) (d : Occupation (Fin n)) :
    opticalCoeff x d = ∏ i, opticalCoeff (recordCopy n x i) (outcomeOccupationCopies n d i) := by
  simp only [opticalCoeff, exponentialCoeff]
  rw [opticalNormalization_product, outcomeOccupationWeight_product]
  simp only [Fintype.prod_unique, recordCopy_apply, outcomeOccupationCopies_apply,
    Finset.prod_mul_distrib, Finset.prod_div_distrib, Complex.ofReal_prod]

theorem conjugateFiniteCopyOutcome_record (n : ℕ) (y : Outcome n) (i : Fin n) :
    recordCopy n (conjugateFiniteCopyOutcome n y) i = conjugateOneCopyOutcome (recordCopy n y i) := by
  apply PiLp.ext
  intro r
  rfl

theorem gaussianDensity_record_product (n : ℕ) (s : ℝ) (y : Outcome n) :
    gaussianDensity n s y = ∏ i, gaussianDensity 1 s (recordCopy n y i) := by
  simp only [gaussianDensity_eq_prod, Fintype.prod_unique, recordCopy_apply]

theorem bobNormalization_record_product (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) :
    Real.pi ^ n * gaussianDensity n (bobVariance Λ) y =
      ∏ i, (Real.pi * gaussianDensity 1 (bobVariance Λ) (recordCopy n y i)) := by
  rw [gaussianDensity_record_product]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem bobNormalizationCoefficient_record_product (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    ((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ) =
      ∏ i, ((Real.sqrt (Real.pi * gaussianDensity 1 (bobVariance Λ) (recordCopy n y i)))⁻¹ : ℂ) := by
  rw [bobNormalization_record_product, Real.sqrt_prod _ (fun i _ =>
    (bobNormalization_pos Λ hΛ (recordCopy n y i)).le)]
  simp only [Finset.prod_inv_distrib, Complex.ofReal_prod]

end CVQKD.Components
