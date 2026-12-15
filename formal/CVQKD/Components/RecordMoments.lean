import CVQKD.Components.GaussianMoments
import CVQKD.Components.ClassicalLaw
import Mathlib.MeasureTheory.Group.Prod

/-!
# Actual moments of the original joint classical records

The exact original component density is used throughout the public statements.
The proof transports its proved classical trace law by a volume-preserving shear
to independent original Gaussian densities. No Gaussian hypothesis is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private def recordShear (n : ℕ) (k : ℂ) : Records n ≃ᵐ Records n where
  toFun z := (z.1 + k • z.2, z.2)
  invFun z := (z.1 - k • z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : Records n => (z.1 + k • z.2, z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Records n => (z.1 - k • z.2, z.2))
    fun_prop

private theorem recordShear_measurePreserving (n : ℕ) (k : ℂ) :
    MeasurePreserving (recordShear n k) (recordMeasure n) (recordMeasure n) := by
  have hp : MeasurePreserving (fun z : Records n => (z.1, z.2 + k • z.1))
      (recordMeasure n) (recordMeasure n) :=
    (MeasurePreserving.id (volume : Measure (Outcome n))).skew_product
      (g := fun x y : Outcome n => y + k • x) (by fun_prop)
      (Filter.Eventually.of_forall (fun y => (measurePreserving_add_right volume (k • y)).map_eq))
  have hswap : MeasurePreserving (Prod.swap : Records n → Records n)
      (recordMeasure n) (recordMeasure n) := Measure.measurePreserving_swap
  exact hswap.comp (hp.comp hswap)

private def conditionalCoefficient (Λ : ParameterMatrix) : ℂ :=
  conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)

private def shearWeighted (n : ℕ) (Λ : ParameterMatrix) (f : Records n → ℂ)
    (z : Records n) : ℂ :=
  f (recordShear n (conditionalCoefficient Λ) z) *
    (gaussianDensity n (schurVariance Λ) z.1 : ℂ) *
    (gaussianDensity n (bobVariance Λ) z.2 : ℂ)

private theorem actual_weight_shear (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (f : Records n → ℂ) (z : Records n) :
    f (recordShear n (conditionalCoefficient Λ) z) *
      (realTrace (componentDensity n Set.univ Λ
        (recordShear n (conditionalCoefficient Λ) z)) : ℂ) =
      shearWeighted n Λ f z := by
  rw [componentDensity_trace_eq_classicalDensity n hn Λ hΛ]
  simp only [shearWeighted, classicalDensity, recordShear, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk, conditionalCoefficient, add_sub_cancel_right, Complex.ofReal_mul]
  ring

private theorem integrable_actual_weight_of_shear (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (f : Records n → ℂ)
    (hi : Integrable (shearWeighted n Λ f) (recordMeasure n)) :
    Integrable (fun z : Records n => f z *
      (realTrace (componentDensity n Set.univ Λ z) : ℂ)) (recordMeasure n) := by
  apply ((recordShear_measurePreserving n (conditionalCoefficient Λ)).integrable_comp_emb
    (recordShear n (conditionalCoefficient Λ)).measurableEmbedding).mp
  apply hi.congr
  filter_upwards with z
  exact (actual_weight_shear n hn Λ hΛ f z).symm

private theorem integral_actual_weight_eq_shear (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (f : Records n → ℂ) :
    (∫ z : Records n, f z * (realTrace (componentDensity n Set.univ Λ z) : ℂ)
      ∂recordMeasure n) = ∫ z : Records n, shearWeighted n Λ f z ∂recordMeasure n := by
  rw [← (recordShear_measurePreserving n (conditionalCoefficient Λ)).integral_comp
    (recordShear n (conditionalCoefficient Λ)).measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall (actual_weight_shear n hn Λ hΛ f))

private def productWeight (n : ℕ) (s t : ℝ) (f g : Outcome n → ℂ) (z : Records n) : ℂ :=
  (f z.1 * (gaussianDensity n s z.1 : ℂ)) *
    (g z.2 * (gaussianDensity n t z.2 : ℂ))

private theorem integrable_productWeight (n : ℕ) (s t : ℝ) (f g : Outcome n → ℂ)
    (hf : Integrable (fun x => f x * (gaussianDensity n s x : ℂ)))
    (hg : Integrable (fun y => g y * (gaussianDensity n t y : ℂ))) :
    Integrable (productWeight n s t f g) (recordMeasure n) := hf.mul_prod hg

private theorem integral_productWeight (n : ℕ) (s t : ℝ) (f g : Outcome n → ℂ) :
    (∫ z : Records n, productWeight n s t f g z ∂recordMeasure n) =
      (∫ x : Outcome n, f x * (gaussianDensity n s x : ℂ)) *
        (∫ y : Outcome n, g y * (gaussianDensity n t y : ℂ)) :=
  integral_prod_mul (fun x : Outcome n => f x * (gaussianDensity n s x : ℂ))
    (fun y : Outcome n => g y * (gaussianDensity n t y : ℂ))

private theorem integrable_gaussian_mass (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : Outcome n => (1 : ℂ) * (gaussianDensity n s y : ℂ)) := by
  have hi := Complex.ofRealCLM.integrable_comp (integrable_gaussianDensity n hs)
  simpa only [one_mul, Complex.ofRealCLM_apply] using hi

private theorem integral_gaussian_mass (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ y : Outcome n, (gaussianDensity n s y : ℂ)) = 1 := by
  simp only [integral_complex_ofReal, integral_gaussianDensity n hs, Complex.ofReal_one]

private theorem integrable_gaussian_conj_first (n : ℕ) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    Integrable (fun y : Outcome n => conj (y i) * (gaussianDensity n s y : ℂ)) := by
  apply (integrable_gaussianDensity_first n hs i).congr'
  · apply Continuous.aestronglyMeasurable
    unfold gaussianDensity
    fun_prop
  · filter_upwards with y
    simp only [norm_mul, Complex.norm_conj]

private theorem integral_gaussian_conj_first (n : ℕ) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    (∫ y : Outcome n, conj (y i) * (gaussianDensity n s y : ℂ)) = 0 := by
  have he (y : Outcome n) : conj (y i) * (gaussianDensity n s y : ℂ) =
      conj (y i * (gaussianDensity n s y : ℂ)) := by simp
  simp_rw [he]
  rw [integral_conj, integral_gaussianDensity_first n hs i, map_zero]

private theorem coefficient_cross (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    conj (conditionalCoefficient Λ) * (bobVariance Λ : ℂ) = recordedCorrelation Λ := by
  have hb : (bobVariance Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)))
  simp only [conditionalCoefficient, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal]
  exact div_mul_cancel₀ _ hb

private theorem coefficient_alice (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (schurVariance Λ : ℂ) + conj (conditionalCoefficient Λ) *
      conditionalCoefficient Λ * (bobVariance Λ : ℂ) = (aliceVariance Λ : ℂ) := by
  have hb : (bobVariance Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)))
  have hc : ((‖recordedCorrelation Λ‖ ^ 2 : ℝ) : ℂ) =
      recordedCorrelation Λ * conj (recordedCorrelation Λ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [schurVariance, conditionalCoefficient, map_div₀, starRingEnd_self_apply,
    Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_div]
  rw [hc]
  field_simp
  ring

private theorem shear_bob_first (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i : Fin n) :
    Integrable (shearWeighted n Λ (fun z => z.2 i)) (recordMeasure n) ∧
      (∫ z : Records n, shearWeighted n Λ (fun z => z.2 i) z ∂recordMeasure n) = 0 := by
  have hb := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hs : 0 < schurVariance Λ := schurVariance_pos Λ hΛ
  have he : shearWeighted n Λ (fun z => z.2 i) =
      productWeight n (schurVariance Λ) (bobVariance Λ) (fun _ => 1) (fun y => y i) := by
    funext z
    simp only [shearWeighted, productWeight, recordShear, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, one_mul]
    ring
  rw [he]
  refine ⟨integrable_productWeight n _ _ _ _ (integrable_gaussian_mass n hs)
    (integrable_gaussianDensity_first n hb i), ?_⟩
  rw [integral_productWeight]
  simp only [one_mul, integral_gaussian_mass n hs, integral_gaussianDensity_first n hb i, mul_zero]

private theorem shear_alice_first (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i : Fin n) :
    Integrable (shearWeighted n Λ (fun z => z.1 i)) (recordMeasure n) ∧
      (∫ z : Records n, shearWeighted n Λ (fun z => z.1 i) z ∂recordMeasure n) = 0 := by
  have hb := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hs : 0 < schurVariance Λ := schurVariance_pos Λ hΛ
  let U := productWeight n (schurVariance Λ) (bobVariance Λ) (fun x => x i) (fun _ => 1)
  let Y := productWeight n (schurVariance Λ) (bobVariance Λ) (fun _ => 1) (fun y => y i)
  have hU : Integrable U (recordMeasure n) := integrable_productWeight n _ _ _ _
    (integrable_gaussianDensity_first n hs i) (integrable_gaussian_mass n hb)
  have hY : Integrable Y (recordMeasure n) := integrable_productWeight n _ _ _ _
    (integrable_gaussian_mass n hs) (integrable_gaussianDensity_first n hb i)
  have he : shearWeighted n Λ (fun z => z.1 i) =
      (fun z => U z + conditionalCoefficient Λ * Y z) := by
    funext z
    simp only [shearWeighted, U, Y, productWeight, recordShear, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
    ring
  rw [he]
  refine ⟨hU.add (hY.const_mul _), ?_⟩
  rw [integral_add hU (hY.const_mul _), integral_const_mul]
  simp only [U, Y, integral_productWeight, integral_gaussianDensity_first n hs i,
    integral_gaussianDensity_first n hb i, zero_mul, mul_zero, add_zero]

private theorem shear_bob_covariance (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i j : Fin n) :
    Integrable (shearWeighted n Λ (fun z => conj (z.2 i) * z.2 j)) (recordMeasure n) ∧
      (∫ z : Records n, shearWeighted n Λ (fun z => conj (z.2 i) * z.2 j) z
        ∂recordMeasure n) = if i = j then (bobVariance Λ : ℂ) else 0 := by
  have hb := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hs : 0 < schurVariance Λ := schurVariance_pos Λ hΛ
  have he : shearWeighted n Λ (fun z => conj (z.2 i) * z.2 j) =
      productWeight n (schurVariance Λ) (bobVariance Λ)
        (fun _ => 1) (fun y => conj (y i) * y j) := by
    funext z
    simp only [shearWeighted, productWeight, recordShear, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, one_mul]
    ring
  rw [he]
  refine ⟨integrable_productWeight n _ _ _ _ (integrable_gaussian_mass n hs)
    (integrable_gaussianDensity_covariance n hb i j), ?_⟩
  rw [integral_productWeight]
  simp only [one_mul, integral_gaussian_mass n hs, integral_gaussianDensity_covariance n hb i j]

private theorem shear_cross_covariance (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i j : Fin n) :
    Integrable (shearWeighted n Λ (fun z => conj (z.1 i) * z.2 j)) (recordMeasure n) ∧
      (∫ z : Records n, shearWeighted n Λ (fun z => conj (z.1 i) * z.2 j) z
        ∂recordMeasure n) = if i = j then recordedCorrelation Λ else 0 := by
  have hb := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hs : 0 < schurVariance Λ := schurVariance_pos Λ hΛ
  let U := productWeight n (schurVariance Λ) (bobVariance Λ)
    (fun x => conj (x i)) (fun y => y j)
  let Y := productWeight n (schurVariance Λ) (bobVariance Λ)
    (fun _ => 1) (fun y => conj (y i) * y j)
  have hU : Integrable U (recordMeasure n) := integrable_productWeight n _ _ _ _
    (integrable_gaussian_conj_first n hs i) (integrable_gaussianDensity_first n hb j)
  have hY : Integrable Y (recordMeasure n) := integrable_productWeight n _ _ _ _
    (integrable_gaussian_mass n hs) (integrable_gaussianDensity_covariance n hb i j)
  have he : shearWeighted n Λ (fun z => conj (z.1 i) * z.2 j) =
      (fun z => U z + conj (conditionalCoefficient Λ) * Y z) := by
    funext z
    simp only [shearWeighted, U, Y, productWeight, recordShear, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_add, map_mul, one_mul]
    ring
  rw [he]
  refine ⟨hU.add (hY.const_mul _), ?_⟩
  rw [integral_add hU (hY.const_mul _), integral_const_mul]
  simp only [U, Y, integral_productWeight, integral_gaussian_conj_first n hs i,
    integral_gaussianDensity_first n hb j, integral_gaussian_mass n hs,
    integral_gaussianDensity_covariance n hb i j, zero_mul, zero_add, one_mul]
  by_cases hij : i = j <;> simp only [hij, if_true, if_false, mul_zero]
  exact coefficient_cross Λ hΛ

private theorem shear_alice_covariance (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i j : Fin n) :
    Integrable (shearWeighted n Λ (fun z => conj (z.1 i) * z.1 j)) (recordMeasure n) ∧
      (∫ z : Records n, shearWeighted n Λ (fun z => conj (z.1 i) * z.1 j) z
        ∂recordMeasure n) = if i = j then (aliceVariance Λ : ℂ) else 0 := by
  have hb := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hs : 0 < schurVariance Λ := schurVariance_pos Λ hΛ
  let T₀ := productWeight n (schurVariance Λ) (bobVariance Λ)
    (fun x => conj (x i) * x j) (fun _ => 1)
  let T₁ := productWeight n (schurVariance Λ) (bobVariance Λ)
    (fun x => conj (x i)) (fun y => y j)
  let T₂ := productWeight n (schurVariance Λ) (bobVariance Λ)
    (fun x => x j) (fun y => conj (y i))
  let T₃ := productWeight n (schurVariance Λ) (bobVariance Λ)
    (fun _ => 1) (fun y => conj (y i) * y j)
  have h₀ : Integrable T₀ (recordMeasure n) := integrable_productWeight n _ _ _ _
    (integrable_gaussianDensity_covariance n hs i j) (integrable_gaussian_mass n hb)
  have h₁ : Integrable T₁ (recordMeasure n) := integrable_productWeight n _ _ _ _
    (integrable_gaussian_conj_first n hs i) (integrable_gaussianDensity_first n hb j)
  have h₂ : Integrable T₂ (recordMeasure n) := integrable_productWeight n _ _ _ _
    (integrable_gaussianDensity_first n hs j) (integrable_gaussian_conj_first n hb i)
  have h₃ : Integrable T₃ (recordMeasure n) := integrable_productWeight n _ _ _ _
    (integrable_gaussian_mass n hs) (integrable_gaussianDensity_covariance n hb i j)
  let k := conditionalCoefficient Λ
  have he : shearWeighted n Λ (fun z => conj (z.1 i) * z.1 j) =
      (fun z => T₀ z + k * T₁ z + conj k * T₂ z + (conj k * k) * T₃ z) := by
    funext z
    simp only [shearWeighted, T₀, T₁, T₂, T₃, k, productWeight, recordShear,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, map_add, map_mul, one_mul]
    ring
  rw [he]
  have h₀₁ : Integrable (fun z => T₀ z + k * T₁ z) (recordMeasure n) := h₀.add (h₁.const_mul k)
  have h₀₁₂ : Integrable (fun z => T₀ z + k * T₁ z + conj k * T₂ z) (recordMeasure n) :=
    h₀₁.add (h₂.const_mul (conj k))
  refine ⟨h₀₁₂.add (h₃.const_mul (conj k * k)), ?_⟩
  rw [integral_add h₀₁₂ (h₃.const_mul (conj k * k)),
    integral_add h₀₁ (h₂.const_mul (conj k)), integral_add h₀ (h₁.const_mul k)]
  simp only [integral_const_mul, T₀, T₁, T₂, T₃, integral_productWeight,
    integral_gaussianDensity_covariance n hs i j, integral_gaussianDensity_covariance n hb i j,
    integral_gaussian_conj_first n hs i, integral_gaussian_conj_first n hb i,
    integral_gaussianDensity_first n hs j, integral_gaussianDensity_first n hb j,
    integral_gaussian_mass n hs, integral_gaussian_mass n hb,
    mul_zero, add_zero, mul_one, one_mul]
  by_cases hij : i = j <;> simp only [hij, if_true, if_false, mul_zero, add_zero]
  exact coefficient_alice Λ hΛ

/-- Absolute integrability of an Alice coordinate under the original full
unaccepted component output. -/
theorem integrable_componentDensity_alice_first (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i : Fin n) :
    Integrable (fun z : Records n => z.1 i *
      (realTrace (componentDensity n Set.univ Λ z) : ℂ)) (recordMeasure n) :=
  integrable_actual_weight_of_shear n hn Λ hΛ _ (shear_alice_first n Λ hΛ i).1

/-- The actual original Alice record has exactly zero mean. -/
theorem integral_componentDensity_alice_first (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i : Fin n) :
    (∫ z : Records n, z.1 i * (realTrace (componentDensity n Set.univ Λ z) : ℂ)
      ∂recordMeasure n) = 0 :=
  (integral_actual_weight_eq_shear n hn Λ hΛ (fun z => z.1 i)).trans
    (shear_alice_first n Λ hΛ i).2

/-- Absolute integrability of a Bob coordinate under the original full
unaccepted component output. -/
theorem integrable_componentDensity_bob_first (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i : Fin n) :
    Integrable (fun z : Records n => z.2 i *
      (realTrace (componentDensity n Set.univ Λ z) : ℂ)) (recordMeasure n) :=
  integrable_actual_weight_of_shear n hn Λ hΛ _ (shear_bob_first n Λ hΛ i).1

/-- The actual original Bob record has exactly zero mean. -/
theorem integral_componentDensity_bob_first (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i : Fin n) :
    (∫ z : Records n, z.2 i * (realTrace (componentDensity n Set.univ Λ z) : ℂ)
      ∂recordMeasure n) = 0 :=
  (integral_actual_weight_eq_shear n hn Λ hΛ (fun z => z.2 i)).trans
    (shear_bob_first n Λ hΛ i).2

/-- Absolute integrability of every original Alice covariance weight. -/
theorem integrable_componentDensity_alice_covariance (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i j : Fin n) :
    Integrable (fun z : Records n => conj (z.1 i) * z.1 j *
      (realTrace (componentDensity n Set.univ Λ z) : ℂ)) (recordMeasure n) :=
  integrable_actual_weight_of_shear n hn Λ hΛ _ (shear_alice_covariance n Λ hΛ i j).1

/-- `aliceVariance` is the actual original Alice covariance diagonal, and all
cross-coordinate Alice covariances vanish. -/
theorem integral_componentDensity_alice_covariance (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i j : Fin n) :
    (∫ z : Records n, conj (z.1 i) * z.1 j *
      (realTrace (componentDensity n Set.univ Λ z) : ℂ) ∂recordMeasure n) =
      if i = j then (aliceVariance Λ : ℂ) else 0 :=
  (integral_actual_weight_eq_shear n hn Λ hΛ (fun z => conj (z.1 i) * z.1 j)).trans
    (shear_alice_covariance n Λ hΛ i j).2

/-- Absolute integrability of every original Bob covariance weight. -/
theorem integrable_componentDensity_bob_covariance (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i j : Fin n) :
    Integrable (fun z : Records n => conj (z.2 i) * z.2 j *
      (realTrace (componentDensity n Set.univ Λ z) : ℂ)) (recordMeasure n) :=
  integrable_actual_weight_of_shear n hn Λ hΛ _ (shear_bob_covariance n Λ hΛ i j).1

/-- `bobVariance` is the actual original Bob covariance diagonal, and all
cross-coordinate Bob covariances vanish. -/
theorem integral_componentDensity_bob_covariance (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i j : Fin n) :
    (∫ z : Records n, conj (z.2 i) * z.2 j *
      (realTrace (componentDensity n Set.univ Λ z) : ℂ) ∂recordMeasure n) =
      if i = j then (bobVariance Λ : ℂ) else 0 :=
  (integral_actual_weight_eq_shear n hn Λ hΛ (fun z => conj (z.2 i) * z.2 j)).trans
    (shear_bob_covariance n Λ hΛ i j).2

/-- Absolute integrability of every original Alice--Bob covariance weight. -/
theorem integrable_componentDensity_cross_covariance (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i j : Fin n) :
    Integrable (fun z : Records n => conj (z.1 i) * z.2 j *
      (realTrace (componentDensity n Set.univ Λ z) : ℂ)) (recordMeasure n) :=
  integrable_actual_weight_of_shear n hn Λ hΛ _ (shear_cross_covariance n Λ hΛ i j).1

/-- The original recorded convention is exactly `E[conj X_i * Y_j] = c δᵢⱼ`,
where `c = recordedCorrelation Λ`; no conjugation convention is changed. -/
theorem integral_componentDensity_cross_covariance (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (i j : Fin n) :
    (∫ z : Records n, conj (z.1 i) * z.2 j *
      (realTrace (componentDensity n Set.univ Λ z) : ℂ) ∂recordMeasure n) =
      if i = j then recordedCorrelation Λ else 0 :=
  (integral_actual_weight_eq_shear n hn Λ hΛ (fun z => conj (z.1 i) * z.2 j)).trans
    (shear_cross_covariance n Λ hΛ i j).2

end CVQKD.Components
