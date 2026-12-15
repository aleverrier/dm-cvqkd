import CVQKD.Components.ActualABNormalForm
import CVQKD.Components.ActualEveMarginal
import CVQKD.TraceClass.PositiveSpectralSupport

/-! The actual unconditional one-copy Eve spectrum. The opposite marginal is
identified by full optical resolution; strictly zero columns are removed before
normalization, and no statement equates the two full kernel multiplicities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def unconditionalWeight (Λ : ParameterMatrix) (k : ℕ × ℕ) : ℝ :=
  twoModeThermalWeight (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ) k

theorem unconditionalWeight_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : ℕ × ℕ) : 0 ≤ unconditionalWeight Λ k :=
  twoModeThermalWeight_nonneg (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
    (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ) k

def unconditionalEveColumn (Λ : ParameterMatrix) (k : ℕ × ℕ) : CanonicalCopy 1 :=
  eveBra (squeezingMap (unconditionalSqueezing Λ) (twoModeBasis k)) (componentVector 1 Λ)

theorem unconditionalEveColumn_gram (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j k : ℕ × ℕ) :
    inner ℂ (unconditionalEveColumn Λ j) (unconditionalEveColumn Λ k) =
      if j = k then (unconditionalWeight Λ j : ℂ) else 0 := by
  rw [unconditionalEveColumn, unconditionalEveColumn, ← pureHonestMarginal_inner]
  change inner ℂ
    (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis k))
    (operator (actualABMarginal Λ)
      (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis j))) = _
  rw [actualABMarginal_squeezedBasis_eigen Λ hΛ, inner_smul_right,
    (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ)).inner_map_map,
    twoModeBasis_inner]
  by_cases hj : j = k
  · subst j; simp [unconditionalWeight]
  · simp only [if_neg hj, if_neg (Ne.symm hj), mul_zero]

theorem unconditionalEveColumn_norm_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : ℕ × ℕ) :
    ‖unconditionalEveColumn Λ k‖ ^ 2 = unconditionalWeight Λ k := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), unconditionalEveColumn_gram Λ hΛ, if_pos rfl]
  rfl

theorem unconditionalEveColumn_eq_zero (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : ℕ × ℕ)
    (hk : unconditionalWeight Λ k = 0) : unconditionalEveColumn Λ k = 0 := by
  have h := unconditionalEveColumn_norm_sq Λ hΛ k
  rw [hk] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (unconditionalEveColumn Λ k)])

theorem unconditionalEveColumn_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    HasSum (fun k => rankOneHermitian (unconditionalEveColumn Λ k)) (eveMarginal 1 Λ) := by
  let V := squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ)
  let ψ := eveUnitary V.symm (componentVector 1 Λ)
  have hc (k : ℕ × ℕ) : ψ (twoOccupation k) = unconditionalEveColumn Λ k := by
    rw [← eveBra_occupationKet, ← twoModeBasis_eq_ket]
    change eveBra (twoModeBasis k) (eveUnitary V.symm (componentVector 1 Λ)) = _
    rw [eveBra_eveUnitary]
    rfl
  have h := twoOccupation.hasSum_iff.mpr (pureEveMarginal_hasSum ψ)
  change HasSum (fun k => rankOneHermitian (ψ (twoOccupation k))) (pureEveMarginal ψ) at h
  simp only [hc] at h
  dsimp only [ψ] at h
  rw [pureEveMarginal_eveUnitary, componentVector_eveMarginal 1 (by omega) Λ hΛ] at h
  exact h

def PositiveUnconditionalIndex (Λ : ParameterMatrix) := {k : ℕ × ℕ // 0 < unconditionalWeight Λ k}

def unconditionalSpectralVector (Λ : ParameterMatrix) (k : PositiveUnconditionalIndex Λ) :
    CanonicalCopy 1 :=
  ((Real.sqrt (unconditionalWeight Λ k.val))⁻¹ : ℂ) • unconditionalEveColumn Λ k.val

private theorem unconditionalCoefficient_norm_sq {p : ℝ} (hp : 0 < p) :
    ‖((Real.sqrt p)⁻¹ : ℂ)‖ ^ 2 = p⁻¹ := by
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  rw [Real.sq_sqrt hp.le]

theorem unconditionalSpectralVector_norm_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : PositiveUnconditionalIndex Λ) :
    ‖unconditionalSpectralVector Λ k‖ ^ 2 = 1 := by
  rw [unconditionalSpectralVector, norm_smul, mul_pow, unconditionalCoefficient_norm_sq k.property,
    unconditionalEveColumn_norm_sq Λ hΛ, inv_mul_cancel₀ k.property.ne']

theorem unconditionalSpectralVector_orthonormal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : Orthonormal ℂ (unconditionalSpectralVector Λ) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  by_cases hj : j = k
  · subst k
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
    change (Complex.ofReal ‖unconditionalSpectralVector Λ j‖) ^ 2 = Complex.ofReal 1
    rw [← Complex.ofReal_pow, unconditionalSpectralVector_norm_sq Λ hΛ j]
  · have hjv : j.val ≠ k.val := fun h => hj (Subtype.ext h)
    rw [if_neg hj, unconditionalSpectralVector, unconditionalSpectralVector,
      inner_smul_left, inner_smul_right, unconditionalEveColumn_gram Λ hΛ, if_neg hjv]
    simp

theorem unconditionalSpectralVector_weighted_rankOne (Λ : ParameterMatrix)
    (k : PositiveUnconditionalIndex Λ) :
    unconditionalWeight Λ k.val • rankOneHermitian (unconditionalSpectralVector Λ k) =
      rankOneHermitian (unconditionalEveColumn Λ k.val) := by
  rw [unconditionalSpectralVector, rankOneHermitian_smul_complex,
    unconditionalCoefficient_norm_sq k.property, smul_smul, mul_inv_cancel₀ k.property.ne', one_smul]

theorem unconditionalSpectralVector_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    HasSum (fun k : PositiveUnconditionalIndex Λ =>
      unconditionalWeight Λ k.val • rankOneHermitian (unconditionalSpectralVector Λ k))
        (eveMarginal 1 Λ) := by
  simp only [unconditionalSpectralVector_weighted_rankOne]
  apply (hasSum_subtype_iff_of_support_subset (s := {k : ℕ × ℕ | 0 < unconditionalWeight Λ k}) ?_).mpr
    (unconditionalEveColumn_hasSum Λ hΛ)
  intro k hk
  by_contra hkp
  have hz : unconditionalWeight Λ k = 0 :=
    le_antisymm (le_of_not_gt hkp) (unconditionalWeight_nonneg Λ hΛ k)
  have hv := unconditionalEveColumn_eq_zero Λ hΛ k hz
  have hr : rankOneHermitian (unconditionalEveColumn Λ k) = 0 := by
    apply norm_eq_zero.mp
    rw [rankOneHermitian_norm, hv, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0)]
  exact hk hr

theorem unconditionalSpectralVector_eigen (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : PositiveUnconditionalIndex Λ) :
    operator (eveMarginal 1 Λ) (unconditionalSpectralVector Λ k) =
      (unconditionalWeight Λ k.val : ℂ) • unconditionalSpectralVector Λ k :=
  orthonormal_series_eigen (unconditionalSpectralVector_orthonormal Λ hΛ)
    (unconditionalSpectralVector_hasSum Λ hΛ) k

theorem unconditionalSpectralVector_support (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (Submodule.span ℂ (Set.range (unconditionalSpectralVector Λ))).topologicalClosure =
      (LinearMap.ker (operator (eveMarginal 1 Λ)).toLinearMap)ᗮ :=
  positive_orthonormal_series_support (fun k => k.property)
    (unconditionalSpectralVector_orthonormal Λ hΛ) (unconditionalSpectralVector_hasSum Λ hΛ)

/-- Exact literal actual one-copy marginal endpoint, with strictly positive
weight indexing, genuine trace-norm HasSum, and the actual operator support. -/
theorem eveMarginal_one_positive_spectralResolution :
    ∀ (Λ : ParameterMatrix), (1 - Λ * Λ.conjTranspose).PosDef →
    let a := 2 * aliceVariance Λ - 1
    let b := 2 * bobVariance Λ - 1
    let c := recordedCorrelation Λ
    let Δ := Real.sqrt ((a + b) ^ 2 - 16 * Complex.normSq c)
    let ν₁ := (Δ + a - b) / 2
    let ν₂ := (Δ - a + b) / 2
    let r₁ := (ν₁ - 1) / (ν₁ + 1)
    let r₂ := (ν₂ - 1) / (ν₂ + 1)
    let p := fun k : ℕ × ℕ => (1 - r₁) * (1 - r₂) * r₁ ^ k.1 * r₂ ^ k.2
    0 ≤ r₁ ∧ r₁ < 1 ∧ 0 ≤ r₂ ∧ r₂ < 1 ∧
    ∃ e : {k : ℕ × ℕ // 0 < p k} → CanonicalCopy 1,
      Orthonormal ℂ e ∧
      (∀ k, operator (eveMarginal 1 Λ) (e k) = (p k.val : ℂ) • e k) ∧
      HasSum (fun k => p k.val • rankOneHermitian (e k)) (eveMarginal 1 Λ) ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure =
        (LinearMap.ker (operator (eveMarginal 1 Λ)).toLinearMap)ᗮ := by
  intro Λ hΛ
  dsimp only
  have hD := spectralDiscriminant_normSq Λ
  unfold quantumA quantumB at hD
  rw [hD]
  exact ⟨unconditionalFirstRatio_nonneg Λ hΛ, unconditionalFirstRatio_lt_one Λ hΛ,
    unconditionalSecondRatio_nonneg Λ hΛ, unconditionalSecondRatio_lt_one Λ hΛ,
    unconditionalSpectralVector Λ, unconditionalSpectralVector_orthonormal Λ hΛ,
    unconditionalSpectralVector_eigen Λ hΛ, unconditionalSpectralVector_hasSum Λ hΛ,
    unconditionalSpectralVector_support Λ hΛ⟩

end CVQKD.Components
