import CVQKD.Components.OneCopyConditionalKernel
import CVQKD.TraceClass.PositiveSpectralSupport

/-! The actual Bob-conditioned one-copy Eve spectrum, transferred through the
countable columns of the actual normalized pure AE vector. Zero-weight columns
are removed before normalization. No equality of full kernel multiplicities
or unitary equivalence of the Alice and Eve spaces is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def oneCopyEveColumn (Λ : ParameterMatrix) (y : Outcome 1) (k : ℕ) : CanonicalCopy 1 :=
  eveBra (displacement (conditionalDisplacement Λ y) (oneModeBasis k))
    (normalizedOneCopyBobVector Λ y)

theorem oneCopyEveColumn_gram (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) (j k : ℕ) :
    inner ℂ (oneCopyEveColumn Λ y j) (oneCopyEveColumn Λ y k) =
      if j = k then (thermalWeight (conditionalRatio Λ) j : ℂ) else 0 := by
  rw [oneCopyEveColumn, oneCopyEveColumn, ← pureHonestMarginal_inner]
  change inner ℂ (displacement (conditionalDisplacement Λ y) (oneModeBasis k))
    (operator (actualAliceGivenBob Λ y)
      (displacement (conditionalDisplacement Λ y) (oneModeBasis j))) = _
  rw [actualAliceGivenBob_eq_displacedThermal Λ hΛ,
    displacedThermalOperator_eigen (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ),
    inner_smul_right, (displacement (conditionalDisplacement Λ y)).inner_map_map, oneModeBasis_inner]
  by_cases hj : j = k
  · subst j; simp
  · simp [hj, Ne.symm hj]

theorem oneCopyEveColumn_norm_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) (k : ℕ) :
    ‖oneCopyEveColumn Λ y k‖ ^ 2 = thermalWeight (conditionalRatio Λ) k := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), oneCopyEveColumn_gram Λ hΛ, if_pos rfl]
  rfl

theorem oneCopyEveColumn_eq_zero (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) (k : ℕ)
    (hk : thermalWeight (conditionalRatio Λ) k = 0) : oneCopyEveColumn Λ y k = 0 := by
  have h := oneCopyEveColumn_norm_sq Λ hΛ y k
  rw [hk] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (oneCopyEveColumn Λ y k)])

/-- The full column series equals the original conditional Eve operator in trace norm. -/
theorem oneCopyEveColumn_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    HasSum (fun k => rankOneHermitian (oneCopyEveColumn Λ y k)) (bobConditional 1 Λ y) := by
  let V := displacement (conditionalDisplacement Λ y)
  let ψ := eveUnitary V.symm (normalizedOneCopyBobVector Λ y)
  have hc (k : ℕ) : ψ (oneOccupation k) = oneCopyEveColumn Λ y k := by
    rw [← eveBra_occupationKet, ← oneModeBasis_eq_ket]
    change eveBra (oneModeBasis k) (eveUnitary V.symm (normalizedOneCopyBobVector Λ y)) = _
    rw [eveBra_eveUnitary]
    rfl
  have h := oneOccupation.hasSum_iff.mpr (pureEveMarginal_hasSum ψ)
  change HasSum (fun k => rankOneHermitian (ψ (oneOccupation k))) (pureEveMarginal ψ) at h
  simp only [hc] at h
  dsimp only [ψ] at h
  rw [pureEveMarginal_eveUnitary, normalizedOneCopyBobVector_eveMarginal Λ hΛ] at h
  exact h

def PositiveConditionalIndex (Λ : ParameterMatrix) :=
  {k : ℕ // 0 < thermalWeight (conditionalRatio Λ) k}

/-- Defined only on the strictly positive weight subtype. -/
def oneCopySpectralVector (Λ : ParameterMatrix) (y : Outcome 1)
    (k : PositiveConditionalIndex Λ) : CanonicalCopy 1 :=
  ((Real.sqrt (thermalWeight (conditionalRatio Λ) k.val))⁻¹ : ℂ) • oneCopyEveColumn Λ y k.val

private theorem spectralCoefficient_norm_sq {p : ℝ} (hp : 0 < p) :
    ‖((Real.sqrt p)⁻¹ : ℂ)‖ ^ 2 = p⁻¹ := by
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  rw [Real.sq_sqrt hp.le]

theorem oneCopySpectralVector_norm_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) (k : PositiveConditionalIndex Λ) :
    ‖oneCopySpectralVector Λ y k‖ ^ 2 = 1 := by
  rw [oneCopySpectralVector, norm_smul, mul_pow, spectralCoefficient_norm_sq k.property,
    oneCopyEveColumn_norm_sq Λ hΛ, inv_mul_cancel₀ k.property.ne']

theorem oneCopySpectralVector_orthonormal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    Orthonormal ℂ (oneCopySpectralVector Λ y) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  by_cases hj : j = k
  · subst k
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
    change (Complex.ofReal ‖oneCopySpectralVector Λ y j‖) ^ 2 = Complex.ofReal 1
    rw [← Complex.ofReal_pow, oneCopySpectralVector_norm_sq Λ hΛ y j]
  · have hjv : j.val ≠ k.val := fun h => hj (Subtype.ext h)
    rw [if_neg hj, oneCopySpectralVector, oneCopySpectralVector,
      inner_smul_left, inner_smul_right, oneCopyEveColumn_gram Λ hΛ, if_neg hjv]
    simp

theorem oneCopySpectralVector_weighted_rankOne (Λ : ParameterMatrix) (y : Outcome 1)
    (k : PositiveConditionalIndex Λ) :
    thermalWeight (conditionalRatio Λ) k.val • rankOneHermitian (oneCopySpectralVector Λ y k) =
      rankOneHermitian (oneCopyEveColumn Λ y k.val) := by
  rw [oneCopySpectralVector, rankOneHermitian_smul_complex, spectralCoefficient_norm_sq k.property,
    smul_smul, mul_inv_cancel₀ k.property.ne', one_smul]

/-- Removing the zero-weight columns preserves the genuine trace-norm series. -/
theorem oneCopySpectralVector_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    HasSum (fun k : PositiveConditionalIndex Λ =>
      thermalWeight (conditionalRatio Λ) k.val • rankOneHermitian (oneCopySpectralVector Λ y k))
        (bobConditional 1 Λ y) := by
  simp only [oneCopySpectralVector_weighted_rankOne]
  apply (hasSum_subtype_iff_of_support_subset (s :=
    {k : ℕ | 0 < thermalWeight (conditionalRatio Λ) k}) ?_).mpr
    (oneCopyEveColumn_hasSum Λ hΛ y)
  intro k hk
  by_contra hkp
  have hz : thermalWeight (conditionalRatio Λ) k = 0 :=
    le_antisymm (le_of_not_gt hkp)
      (thermalWeight_nonneg (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ) k)
  have hv := oneCopyEveColumn_eq_zero Λ hΛ y k hz
  have hr : rankOneHermitian (oneCopyEveColumn Λ y k) = 0 := by
    apply norm_eq_zero.mp
    rw [rankOneHermitian_norm, hv, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0)]
  exact hk hr

theorem oneCopySpectralVector_eigen (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) (k : PositiveConditionalIndex Λ) :
    operator (bobConditional 1 Λ y) (oneCopySpectralVector Λ y k) =
      (thermalWeight (conditionalRatio Λ) k.val : ℂ) • oneCopySpectralVector Λ y k :=
  orthonormal_series_eigen (oneCopySpectralVector_orthonormal Λ hΛ y)
    (oneCopySpectralVector_hasSum Λ hΛ y) k

theorem oneCopySpectralVector_support (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    (Submodule.span ℂ (Set.range (oneCopySpectralVector Λ y))).topologicalClosure =
      (LinearMap.ker (operator (bobConditional 1 Λ y)).toLinearMap)ᗮ :=
  positive_orthonormal_series_support (fun k => k.property)
    (oneCopySpectralVector_orthonormal Λ hΛ y) (oneCopySpectralVector_hasSum Λ hΛ y)

/-- At zero thermal ratio, precisely the vacuum weight remains positive. -/
theorem positiveConditionalIndex_zero_ratio (Λ : ParameterMatrix) (hr : conditionalRatio Λ = 0)
    (k : ℕ) : 0 < thermalWeight (conditionalRatio Λ) k ↔ k = 0 := by
  rw [hr, thermalWeight]
  cases k <;> simp

/-- The exact actual one-copy conditional Eve endpoint, with the original
covariance expression, positive-weight indexing and genuine trace norm. -/
theorem bobConditional_one_positive_spectralResolution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    let vc := aliceVariance Λ - Complex.normSq (recordedCorrelation Λ) / bobVariance Λ
    let rc := 1 - 1 / vc
    let p := fun k : ℕ => (1 - rc) * rc ^ k
    0 ≤ rc ∧ rc < 1 ∧
    ∃ e : {k : ℕ // 0 < p k} → CanonicalCopy 1,
      Orthonormal ℂ e ∧
      (∀ k, operator (bobConditional 1 Λ y) (e k) = (p k.val : ℂ) • e k) ∧
      HasSum (fun k => p k.val • rankOneHermitian (e k)) (bobConditional 1 Λ y) ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure =
        (LinearMap.ker (operator (bobConditional 1 Λ y)).toLinearMap)ᗮ := by
  dsimp only
  rw [Complex.normSq_eq_norm_sq]
  exact ⟨conditionalRatio_nonneg Λ hΛ, conditionalRatio_lt_one Λ hΛ,
    oneCopySpectralVector Λ y, oneCopySpectralVector_orthonormal Λ hΛ y,
    oneCopySpectralVector_eigen Λ hΛ y, oneCopySpectralVector_hasSum Λ hΛ y,
    oneCopySpectralVector_support Λ hΛ y⟩

end CVQKD.Components
