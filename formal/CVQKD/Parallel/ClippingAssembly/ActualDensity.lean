import CVQKD.Parallel.ClippingAssembly.Loss
import CVQKD.Components.MarginalFields

/-! Sequential filtering on the literal, unrestricted Gaussian component
fields. Both honest records remain arguments of every witness density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator
  CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry ContinuousLinearMap

/-- First filtering, retaining both honest records. -/
def firstWitness (n : ℕ) (Λ : ParameterMatrix)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (z : Records n) :
    HermitianTC (CanonicalCopy n) :=
  sandwichMap (G z.2) (componentDensity n Set.univ Λ z)

/-- The full unaccepted sequential-filter witness. -/
def fullWitness (n : ℕ) (Λ : ParameterMatrix)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (z : Records n) :
    HermitianTC (CanonicalCopy n) := sandwichMap F (firstWitness n Λ G z)

/-- The intermediate unconditional marginal, with the actual Gaussian
weight already contained in `bobDensity`. -/
def theta (n : ℕ) (Λ : ParameterMatrix)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) :
    HermitianTC (CanonicalCopy n) :=
  densityIntegral (fun y => sandwichMap (G y) (bobDensity n Λ y)) volume

theorem actualDensity_rankOne (n : ℕ) (Λ : ParameterMatrix) (z : Records n) :
    ∃ v : CanonicalCopy n, componentDensity n Set.univ Λ z = rankOneHermitian v := by
  rw [componentDensity_eq_retainedVector, Set.indicator_univ]
  exact rankOne_smul_nonneg (by positivity) _

theorem firstWitness_positive (n : ℕ) (Λ : ParameterMatrix)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (z : Records n) :
    Positive (firstWitness n Λ G z) :=
  sandwichMap_positive _ (componentDensity_positive n Set.univ Λ z)

theorem fullWitness_positive (n : ℕ) (Λ : ParameterMatrix)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (z : Records n) :
    Positive (fullWitness n Λ F G z) := sandwichMap_positive F (firstWitness_positive n Λ G z)

theorem firstWitness_rankOne (n : ℕ) (Λ : ParameterMatrix)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (z : Records n) :
    ∃ v : CanonicalCopy n, firstWitness n Λ G z = rankOneHermitian v := by
  obtain ⟨v, hv⟩ := actualDensity_rankOne n Λ z
  exact ⟨G z.2 v, by rw [firstWitness, hv, sandwichMap_rankOneHermitian]⟩

theorem firstWitness_measurable (n : ℕ) (Λ : ParameterMatrix)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (firstWitness n Λ G) (recordMeasure n) :=
  sandwichField_measurable (hG.comp_quasiMeasurePreserving quasiMeasurePreserving_snd)
    (componentDensity_integrable_records n MeasurableSet.univ Λ).aestronglyMeasurable

theorem firstWitness_integrable (n : ℕ) (Λ : ParameterMatrix)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Integrable (firstWitness n Λ G) (recordMeasure n) :=
  sandwichField_integrable (hG.comp_quasiMeasurePreserving quasiMeasurePreserving_snd)
    (componentDensity_integrable_records n MeasurableSet.univ Λ)
    (Eventually.of_forall fun z => hGn z.2)

theorem fullWitness_integrable (n : ℕ) (Λ : ParameterMatrix)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Integrable (fullWitness n Λ F G) (recordMeasure n) :=
  (sandwichCLM F).integrable_comp (firstWitness_integrable n Λ hG hGn)

theorem firstWitness_fiber_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    Integrable (fun x => firstWitness n Λ G (x,y)) volume :=
  (sandwichCLM (G y)).integrable_comp (componentDensity_bobFiber_integrable n hn Λ hΛ y)

theorem fullWitness_fiber_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    Integrable (fun x => fullWitness n Λ F G (x,y)) volume :=
  (sandwichCLM F).integrable_comp (firstWitness_fiber_integrable n hn Λ hΛ G y)

theorem firstWitness_bobIntegral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    densityIntegral (fun x => firstWitness n Λ G (x,y)) volume =
      sandwichMap (G y) (bobDensity n Λ y) :=
  (sandwich_densityIntegral (G y) (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Eventually.of_forall fun x => componentDensity_positive n Set.univ Λ (x,y))).symm

theorem fullWitness_bobIntegral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    densityIntegral (fun x => fullWitness n Λ F G (x,y)) volume =
      gaussianDensity n (bobVariance Λ) y •
        sandwichMap F (sandwichMap (G y) (bobConditional n Λ y)) := by
  dsimp only [fullWitness]
  rw [← sandwich_densityIntegral F (firstWitness_fiber_integrable n hn Λ hΛ G y)
    (Eventually.of_forall fun x => firstWitness_positive n Λ G (x,y))]
  rw [firstWitness_bobIntegral n hn Λ hΛ G y,
    bobDensity_eq_density_smul_conditional n hn Λ hΛ y, map_smul, map_smul]

theorem firstMarginal_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Integrable (fun y => sandwichMap (G y) (bobDensity n Λ y)) volume :=
  sandwichField_integrable hG (bobDensity_integrable n hn Λ hΛ) (Eventually.of_forall hGn)

theorem theta_positive (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Positive (theta n Λ G) :=
  densityIntegral_positive (firstMarginal_integrable n hn Λ hΛ hG hGn)
    (Eventually.of_forall fun y => sandwichMap_positive _ (bobDensity_positive n hn Λ hΛ y))

/-- The needed order is on the averaged conditional filtering, not a
pointwise comparison between the full rank-one density and its witness. -/
theorem theta_le_marginal (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1)
    (hGc : ∀ y, operator (sandwichMap (G y) (bobConditional n Λ y)) ≤
      operator (bobConditional n Λ y)) :
    operator (theta n Λ G) ≤ operator (eveMarginal n Λ) := by
  apply densityIntegral_operator_mono (firstMarginal_integrable n hn Λ hΛ hG hGn)
    (bobDensity_integrable n hn Λ hΛ)
    (Eventually.of_forall fun y => sandwichMap_positive _ (bobDensity_positive n hn Λ hΛ y))
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ))
  apply Eventually.of_forall
  intro y
  rw [bobDensity_eq_density_smul_conditional n hn Λ hΛ y, map_smul, map_smul, map_smul]
  exact smul_le_smul_of_nonneg_left (hGc y)
    (gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)

/-- The actual Gaussian-weighted conditional loss is integrable. This
never integrates the normalized conditional state against unweighted volume. -/
theorem weightedConditionalLoss_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    Integrable (fun y => gaussianDensity n (bobVariance Λ) y *
      filterLoss (G y) (bobConditional n Λ y)) volume := by
  have hi := filterLoss_integrable (componentDensity_integrable_records n MeasurableSet.univ Λ)
    (firstWitness_integrable n Λ hG hGn)
  apply hi.integral_prod_right.congr
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [← filterLoss_densityIntegral (G y) (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Eventually.of_forall fun x => componentDensity_positive n Set.univ Λ (x,y))]
  change filterLoss (G y) (bobDensity n Λ y) = _
  rw [bobDensity_eq_density_smul_conditional n hn Λ hΛ y, filterLoss_smul]

/-- The first integrated loss is the Gaussian-weighted conditional loss. -/
theorem firstLoss_integral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    (∫ z, filterLoss (G z.2) (componentDensity n Set.univ Λ z) ∂recordMeasure n) =
      ∫ y, gaussianDensity n (bobVariance Λ) y * filterLoss (G y) (bobConditional n Λ y) := by
  have hi := filterLoss_integrable (componentDensity_integrable_records n MeasurableSet.univ Λ)
    (firstWitness_integrable n Λ hG hGn)
  rw [recordMeasure, integral_prod_symm _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [← filterLoss_densityIntegral (G y) (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Eventually.of_forall fun x => componentDensity_positive n Set.univ Λ (x,y))]
  change filterLoss (G y) (bobDensity n Λ y) = _
  rw [bobDensity_eq_density_smul_conditional n hn Λ hΛ y, filterLoss_smul]

/-- The second integrated loss is the same fixed filter applied to Theta. -/
theorem secondLoss_integral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    {G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n}
    (hG : AEStronglyMeasurable G volume) (hGn : ∀ y, ‖G y‖ ≤ 1) :
    (∫ z, filterLoss F (firstWitness n Λ G z) ∂recordMeasure n) =
      filterLoss F (theta n Λ G) := by
  have hi := filterLoss_integrable (firstWitness_integrable n Λ hG hGn)
    (fullWitness_integrable n Λ F hG hGn)
  rw [recordMeasure, integral_prod_symm _ hi]
  rw [theta, filterLoss_densityIntegral F (firstMarginal_integrable n hn Λ hΛ hG hGn)
    (Eventually.of_forall fun y => sandwichMap_positive _ (bobDensity_positive n hn Λ hΛ y))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [← filterLoss_densityIntegral F (firstWitness_fiber_integrable n hn Λ hΛ G y)
    (Eventually.of_forall fun x => firstWitness_positive n Λ G (x,y)),
    firstWitness_bobIntegral n hn Λ hΛ G y]

end CVQKD.Parallel.ClippingAssembly
