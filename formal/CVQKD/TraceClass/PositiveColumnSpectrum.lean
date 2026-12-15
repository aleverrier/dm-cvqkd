import CVQKD.TraceClass.PositiveSpectralSupport

/-! Normalize strictly positive columns of an already established actual
trace-norm series. Zero columns are removed before square-root division. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.TraceClass.HermitianTC
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positive_spectralResolution_of_columnGram
    (p : I → ℝ) (v : I → H) (T : HermitianTC H) (hp : ∀ i, 0 ≤ p i)
    (hg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0)
    (hs : HasSum (fun i => rankOneHermitian (v i)) T) :
    ∃ e : {i : I // 0 < p i} → H,
      Orthonormal ℂ e ∧
      (∀ i, operator T (e i) = (p i.val : ℂ) • e i) ∧
      HasSum (fun i => p i.val • rankOneHermitian (e i)) T ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure =
        (LinearMap.ker (operator T).toLinearMap)ᗮ := by
  classical
  have hv (i : I) : ‖v i‖ ^ 2 = p i := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hg, if_pos rfl]
    rfl
  have hc {q : ℝ} (hq : 0 < q) : ‖((Real.sqrt q)⁻¹ : ℂ)‖ ^ 2 = q⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    rw [Real.sq_sqrt hq.le]
  let e : {i : I // 0 < p i} → H := fun i => ((Real.sqrt (p i.val))⁻¹ : ℂ) • v i.val
  have he (i : {i : I // 0 < p i}) : ‖e i‖ ^ 2 = 1 := by
    rw [show e i = ((Real.sqrt (p i.val))⁻¹ : ℂ) • v i.val from rfl,
      norm_smul, mul_pow, hc i.property, hv, inv_mul_cancel₀ i.property.ne']
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
      change (Complex.ofReal ‖e i‖) ^ 2 = Complex.ofReal 1
      rw [← Complex.ofReal_pow, he]
    · have hijv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      rw [if_neg hij]
      dsimp only [e]
      rw [inner_smul_left, inner_smul_right, hg, if_neg hijv]
      simp
  have hr (i : {i : I // 0 < p i}) : p i.val • rankOneHermitian (e i) = rankOneHermitian (v i.val) := by
    dsimp only [e]
    rw [rankOneHermitian_smul_complex, hc i.property, smul_smul,
      mul_inv_cancel₀ i.property.ne', one_smul]
  have hseries : HasSum (fun i : {i : I // 0 < p i} => p i.val • rankOneHermitian (e i)) T := by
    simp only [hr]
    apply (hasSum_subtype_iff_of_support_subset (s := {i : I | 0 < p i}) ?_).mpr hs
    intro i hi
    by_contra hip
    have hz : p i = 0 := le_antisymm (le_of_not_gt hip) (hp i)
    apply hi
    apply norm_eq_zero.mp
    rw [rankOneHermitian_norm, hv, hz]
  exact ⟨e, hon, orthonormal_series_eigen hon hseries, hseries,
    positive_orthonormal_series_support (fun i => i.property) hon hseries⟩

end CVQKD.TraceClass.HermitianTC
