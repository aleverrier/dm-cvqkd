import CVQKD.Discrete.Protocol.Density
import CVQKD.Operator.FiniteEnergy
import CVQKD.Invariant.Domination

/-! Exact synthesis of the canonical vector via the inverse of the finite
cutoff restriction of the full coherent mixture. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution
  CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

open CVQKD.Invariant CVQKD.TraceClass
variable {n K : ℕ} {η : ℝ}

theorem cutoff_stable (hn : 4 ≤ n) (hη : η < 1) {v : PhysicalSpace n}
    (hv : v ∈ pairCutoff n K) : truncatedOperator n η v ∈ pairCutoff n K := by
  apply (pairCutoff n K).starProjection_eq_self_iff.mp
  change (pairCutoffProjection n K).comp (truncatedOperator n η) v = _
  rw [← truncatedOperator_cutoff_commutation n hn K hη, ContinuousLinearMap.comp_apply,
    pairCutoffProjection, (pairCutoff n K).starProjection_eq_self_iff.mpr hv]

theorem cutoff_coercivity (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    {v : PhysicalSpace n} (hv : v ∈ pairCutoff n K) :
    (1 - errorBound n K η) * ‖v‖ ^ 2 ≤ (inner ℂ v (truncatedOperator n η v)).re := by
  have h := ((finiteEnergyOperatorDomination n hn K h0 h1).2 v).2
  rw [pairCutoffProjection, (pairCutoff n K).starProjection_eq_self_iff.mpr hv] at h
  rw [truncatedOperator_diagonal n (by omega) h1]
  simpa only [norm_inner_symm v] using h

theorem solve_cutoff (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1) (herr : errorBound n K η < 1)
    {ψ : PhysicalSpace n} (hψ : ψ ∈ pairCutoff n K) :
    ∃ v ∈ pairCutoff n K, truncatedOperator n η v = ψ := by
  let A : pairCutoff n K →ₗ[ℂ] pairCutoff n K :=
    (truncatedOperator n η).toLinearMap.restrict (fun _ hx => cutoff_stable hn h1 hx)
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    have hz : truncatedOperator n η v.val = 0 := congrArg Subtype.val hv
    have he := cutoff_coercivity hn h0 h1 v.property
    rw [hz, inner_zero_right, Complex.zero_re] at he
    have hn' := nonpos_of_mul_nonpos_right he (sub_pos.mpr herr)
    apply Subtype.ext
    simpa using le_antisymm hn' (sq_nonneg _)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) (⟨ψ,hψ⟩ : pairCutoff n K)
  exact ⟨v, v.property, congrArg Subtype.val hv⟩

def expansionCoeff (v : PhysicalSpace n) (X : ParameterMatrix) : ℂ :=
  inner ℂ (normalizedCoherent n X) v

theorem coeff_integrable (hn : 4 ≤ n) (h1 : η < 1) (v : PhysicalSpace n) :
    Integrable (expansionCoeff v) (truncatedMeasure n η) := by
  have := isFiniteMeasure_truncatedMeasure n h1
  apply (integrable_const ‖v‖).mono'
    ((aestronglyMeasurable_normalizedCoherent n (by omega) h1).inner aestronglyMeasurable_const)
  filter_upwards [ae_norm_normalizedCoherent n (by omega) h1] with X hX
  exact (norm_inner_le_norm (normalizedCoherent n X) v).trans_eq (by rw [hX, one_mul])

theorem coeff_bound (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1) (herr : errorBound n K η < 1)
    {v : PhysicalSpace n} (hv : v ∈ pairCutoff n K) (hψ : ‖truncatedOperator n η v‖ ≤ 1) :
    (∫ X, ‖expansionCoeff v X‖ ^ 2 ∂truncatedMeasure n η) ≤ 1 / (1 - errorBound n K η) := by
  have he : (∫ X, ‖expansionCoeff v X‖ ^ 2 ∂truncatedMeasure n η) =
      (inner ℂ v (truncatedOperator n η v)).re := by
    rw [truncatedOperator_diagonal n (by omega) h1]
    simp only [expansionCoeff, norm_inner_symm v]
  have hu : (inner ℂ v (truncatedOperator n η v)).re ≤ ‖v‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hψ))
  rw [he]
  refine hu.trans ((le_div_iff₀ (sub_pos.mpr herr)).mpr ?_)
  by_cases hz : v = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  exact (le_of_eq (by ring : ‖v‖ * (‖v‖ * (1 - errorBound n K η)) =
    (1 - errorBound n K η) * ‖v‖^2)).trans
      (((cutoff_coercivity hn h0 h1 hv).trans hu).trans_eq (mul_one _).symm)

theorem canonical_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1) (herr : errorBound n K η < 1)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ v : PhysicalSpace n, Integrable (expansionCoeff v) (truncatedMeasure n η) ∧
      Integrable (fun X => ‖expansionCoeff v X‖ ^ 2) (truncatedMeasure n η) ∧
      (∫ X, ‖expansionCoeff v X‖ ^ 2 ∂truncatedMeasure n η) ≤ 1 / (1-errorBound n K η) ∧
      (∫ X, expansionCoeff v X • normalizedCoherent n X ∂truncatedMeasure n η) =
        canonicalVector n K (inputMarginal n K ρ) := by
  have hp := inputMarginal_positive n K ρ hρ
  have hm := fixed_vector_mem_pairCutoff n (by omega) K _
    (canonicalVector_fixed n K hp) (canonicalVector_total_support n K _)
  obtain ⟨v,hv,he⟩ := solve_cutoff hn h0 h1 herr hm
  have hu : ‖truncatedOperator n η v‖ ≤ 1 := by
    rw [he]
    exact canonicalVector_norm_le_one n K hp (by rw [inputMarginal_trace n K ρ hk]; exact ht)
  refine ⟨v, coeff_integrable hn h1 v, ((finiteEnergyOperatorDomination n hn K h0 h1).2 v).1,
    coeff_bound hn h0 h1 herr hv hu, ?_⟩
  rw [← he, truncatedOperator, ContinuousLinearMap.integral_apply
    (integrable_coherentRankOne n (by omega) h1)]
  simp only [expansionCoeff, coherentRankOne, InnerProductSpace.rankOne_apply]

end CVQKD.Discrete
