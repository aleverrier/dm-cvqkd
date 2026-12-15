import CVQKD.Components.FiniteMarginalEntries
import CVQKD.Components.OneCopyUnconditionalSpectrum
import CVQKD.Components.OneCopyConditionalSpectrum
import CVQKD.TraceClass.PositiveColumnSpectrum

/-! Both literal actual finite-copy spectral resolutions. The actual
coefficient bridges precede the positive trace-norm column-series transport. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def finiteUnconditionalWeight (n : ℕ) (Λ : ParameterMatrix) (k : Fin n → ℕ × ℕ) : ℝ :=
  ∏ i, unconditionalWeight Λ (k i)

def finiteUnconditionalColumn (n : ℕ) (Λ : ParameterMatrix) (k : Fin n → ℕ × ℕ) : CanonicalCopy n :=
  productEveColumn n (fun _ => unconditionalEveColumn Λ) k

theorem unconditionalEveColumn_norm_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    HasSum (fun k => ‖unconditionalEveColumn Λ k‖ ^ 2) 1 := by
  simp only [unconditionalEveColumn_norm_sq Λ hΛ]
  exact twoModeThermalWeight_hasSum (unconditionalFirstRatio_nonneg Λ hΛ)
    (unconditionalFirstRatio_lt_one Λ hΛ) (unconditionalSecondRatio_nonneg Λ hΛ)
    (unconditionalSecondRatio_lt_one Λ hΛ)

theorem finiteUnconditionalColumn_hasSum (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    HasSum (fun k => rankOneHermitian (finiteUnconditionalColumn n Λ k)) (eveMarginal n Λ) := by
  let v : Fin n → (ℕ × ℕ) → CanonicalCopy 1 := fun _ => unconditionalEveColumn Λ
  have hv (i : Fin n) : HasSum (fun k => ‖v i k‖ ^ 2) 1 := unconditionalEveColumn_norm_hasSum Λ hΛ
  have hs (i : Fin n) : HasSum (fun k => rankOneHermitian (v i k)) (eveMarginal 1 Λ) :=
    unconditionalEveColumn_hasSum Λ hΛ
  have he : productColumnOperator n v = eveMarginal n Λ := by
    apply hermitian_eq_of_occupationEntries
    intro a b
    rw [productColumnOperator_entry n v (fun _ => eveMarginal 1 Λ) hv hs a b,
      eveMarginal_entry_finiteProduct n hn Λ hΛ a b]
  rw [← he]
  exact productColumnOperator_hasSum n v hv

theorem finiteUnconditionalWeight_nonneg (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : Fin n → ℕ × ℕ) :
    0 ≤ finiteUnconditionalWeight n Λ k :=
  Finset.prod_nonneg (fun i _ => unconditionalWeight_nonneg Λ hΛ (k i))

theorem finiteUnconditionalColumn_gram (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j k : Fin n → ℕ × ℕ) :
    inner ℂ (finiteUnconditionalColumn n Λ j) (finiteUnconditionalColumn n Λ k) =
      if j = k then (finiteUnconditionalWeight n Λ j : ℂ) else 0 := by
  have h := productEveColumn_gram n (fun _ => unconditionalEveColumn Λ) (fun _ => unconditionalWeight Λ)
    (fun _ j k => by
      by_cases hjk : j = k <;> simpa only [hjk, if_true, if_false] using unconditionalEveColumn_gram Λ hΛ j k) j k
  by_cases hjk : j = k <;>
    simpa only [hjk, if_true, if_false, finiteUnconditionalColumn, finiteUnconditionalWeight] using h

def finiteConditionalWeight (n : ℕ) (Λ : ParameterMatrix) (k : Fin n → ℕ) : ℝ :=
  ∏ i, thermalWeight (conditionalRatio Λ) (k i)

def finiteConditionalColumn (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) (k : Fin n → ℕ) :
    CanonicalCopy n := productEveColumn n (fun i => oneCopyEveColumn Λ (recordCopy n y i)) k

theorem oneCopyEveColumn_norm_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    HasSum (fun k => ‖oneCopyEveColumn Λ y k‖ ^ 2) 1 := by
  simp only [oneCopyEveColumn_norm_sq Λ hΛ]
  exact thermalWeight_hasSum (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ)

theorem finiteConditionalColumn_hasSum (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    HasSum (fun k => rankOneHermitian (finiteConditionalColumn n Λ y k)) (bobConditional n Λ y) := by
  let v : Fin n → ℕ → CanonicalCopy 1 := fun i => oneCopyEveColumn Λ (recordCopy n y i)
  have hv (i : Fin n) : HasSum (fun k => ‖v i k‖ ^ 2) 1 :=
    oneCopyEveColumn_norm_hasSum Λ hΛ (recordCopy n y i)
  have hs (i : Fin n) : HasSum (fun k => rankOneHermitian (v i k)) (bobConditional 1 Λ (recordCopy n y i)) :=
    oneCopyEveColumn_hasSum Λ hΛ (recordCopy n y i)
  have he : productColumnOperator n v = bobConditional n Λ y := by
    apply hermitian_eq_of_occupationEntries
    intro a b
    rw [productColumnOperator_entry n v (fun i => bobConditional 1 Λ (recordCopy n y i)) hv hs a b,
      bobConditional_entry_finiteProduct n hn Λ hΛ y a b]
  rw [← he]
  exact productColumnOperator_hasSum n v hv

theorem finiteConditionalWeight_nonneg (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : Fin n → ℕ) :
    0 ≤ finiteConditionalWeight n Λ k :=
  Finset.prod_nonneg (fun i _ => thermalWeight_nonneg
    (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ) (k i))

theorem finiteConditionalColumn_gram (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) (j k : Fin n → ℕ) :
    inner ℂ (finiteConditionalColumn n Λ y j) (finiteConditionalColumn n Λ y k) =
      if j = k then (finiteConditionalWeight n Λ j : ℂ) else 0 := by
  have h := productEveColumn_gram n (fun i => oneCopyEveColumn Λ (recordCopy n y i))
    (fun _ => thermalWeight (conditionalRatio Λ))
    (fun i j k => by
      by_cases hjk : j = k <;> simpa only [hjk, if_true, if_false] using
        oneCopyEveColumn_gram Λ hΛ (recordCopy n y i) j k) j k
  by_cases hjk : j = k <;>
    simpa only [hjk, if_true, if_false, finiteConditionalColumn, finiteConditionalWeight] using h

/-- Literal reviewed unconditional endpoint for every positive copy count. -/
theorem eveMarginal_positive_spectralResolution :
    ∀ (n : ℕ), 0 < n → ∀ (Λ : ParameterMatrix), (1 - Λ * Λ.conjTranspose).PosDef →
    let a := 2 * aliceVariance Λ - 1
    let b := 2 * bobVariance Λ - 1
    let c := recordedCorrelation Λ
    let Δ := Real.sqrt ((a + b) ^ 2 - 16 * Complex.normSq c)
    let ν₁ := (Δ + a - b) / 2
    let ν₂ := (Δ - a + b) / 2
    let r₁ := (ν₁ - 1) / (ν₁ + 1)
    let r₂ := (ν₂ - 1) / (ν₂ + 1)
    let p := fun k : Fin n → ℕ × ℕ =>
      ∏ i : Fin n, ((1 - r₁) * (1 - r₂) * r₁ ^ (k i).1 * r₂ ^ (k i).2)
    0 ≤ r₁ ∧ r₁ < 1 ∧ 0 ≤ r₂ ∧ r₂ < 1 ∧
    ∃ e : {k : Fin n → ℕ × ℕ // 0 < p k} → CanonicalCopy n,
      Orthonormal ℂ e ∧
      (∀ k, operator (eveMarginal n Λ) (e k) = (p k.val : ℂ) • e k) ∧
      HasSum (fun k => p k.val • rankOneHermitian (e k)) (eveMarginal n Λ) ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure =
        (LinearMap.ker (operator (eveMarginal n Λ)).toLinearMap)ᗮ := by
  intro n hn Λ hΛ
  dsimp only
  have hD := spectralDiscriminant_normSq Λ
  unfold quantumA quantumB at hD
  rw [hD]
  refine ⟨unconditionalFirstRatio_nonneg Λ hΛ, unconditionalFirstRatio_lt_one Λ hΛ,
    unconditionalSecondRatio_nonneg Λ hΛ, unconditionalSecondRatio_lt_one Λ hΛ, ?_⟩
  exact positive_spectralResolution_of_columnGram (finiteUnconditionalWeight n Λ)
    (finiteUnconditionalColumn n Λ) (eveMarginal n Λ) (finiteUnconditionalWeight_nonneg n Λ hΛ)
    (fun j k => by by_cases hjk : j = k <;> simpa only [hjk, if_true, if_false] using
      finiteUnconditionalColumn_gram n Λ hΛ j k)
    (finiteUnconditionalColumn_hasSum n hn Λ hΛ)

/-- Literal reviewed Bob-conditional endpoint for every actual record. -/
theorem bobConditional_positive_spectralResolution :
    ∀ (n : ℕ), 0 < n → ∀ (Λ : ParameterMatrix), (1 - Λ * Λ.conjTranspose).PosDef →
    ∀ y : Outcome n,
    let vc := aliceVariance Λ - Complex.normSq (recordedCorrelation Λ) / bobVariance Λ
    let rc := 1 - 1 / vc
    let p := fun k : Fin n → ℕ => ∏ i : Fin n, ((1 - rc) * rc ^ (k i))
    0 ≤ rc ∧ rc < 1 ∧
    ∃ e : {k : Fin n → ℕ // 0 < p k} → CanonicalCopy n,
      Orthonormal ℂ e ∧
      (∀ k, operator (bobConditional n Λ y) (e k) = (p k.val : ℂ) • e k) ∧
      HasSum (fun k => p k.val • rankOneHermitian (e k)) (bobConditional n Λ y) ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure =
        (LinearMap.ker (operator (bobConditional n Λ y)).toLinearMap)ᗮ := by
  intro n hn Λ hΛ y
  dsimp only
  rw [Complex.normSq_eq_norm_sq]
  refine ⟨conditionalRatio_nonneg Λ hΛ, conditionalRatio_lt_one Λ hΛ, ?_⟩
  exact positive_spectralResolution_of_columnGram (finiteConditionalWeight n Λ)
    (finiteConditionalColumn n Λ y) (bobConditional n Λ y) (finiteConditionalWeight_nonneg n Λ hΛ)
    (fun j k => by by_cases hjk : j = k <;> simpa only [hjk, if_true, if_false] using
      finiteConditionalColumn_gram n Λ hΛ y j k)
    (finiteConditionalColumn_hasSum n hn Λ hΛ y)

end CVQKD.Components
