import CVQKD.Discrete.Gaussian.Frame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {m n : ℕ} {M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Entrywise conjugation turns a ket in Alice's physical space into
the input column for the conditional amplitude. -/
theorem amplitude_star (ψ : EveSpace (Occupation M) H) (v : Space M) :
    amplitude ψ (star v) = eveBra v ψ := by
  apply ext_inner_left ℂ
  intro u
  rw [← adjoint_inner_left,inner_eveBra]
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro d
  simp only [lp.star_apply,eveCoordinate_apply,amplitude_adjoint,RCLike.inner_apply,
    inner_conj_symm]
  exact mul_comm _ _

theorem conjugate_inner (v w : Space M) :
    inner ℂ (star v) w = inner ℂ (star w) v := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro d
  simp only [lp.star_apply,RCLike.inner_apply,starRingEnd_apply,star_star,mul_comm]

/-- The same frame bound applies at each flag rotation, on the full
copy, and to an arbitrary filtered bounded amplitude. -/
theorem rotated_frame (L : Levels m →L[ℂ] Levels m)
    (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n)) (W : Space (Fin n) →L[ℂ] H) (x : H) :
    ∑ r : Words n m, ‖inner ℂ (W (star (U (aliceSample L r)))) x‖^2 ≤
      (‖L‖^2)^n * ‖adjoint W x‖^2 := by
  let v := star (adjoint W x)
  have he (r : Words n m) : ‖inner ℂ (W (star (U (aliceSample L r)))) x‖ =
      ‖inner ℂ (aliceSample L r) (U.symm v)‖ := by
    rw [← adjoint_inner_right,conjugate_inner, norm_inner_symm]
    change ‖inner ℂ (U _) v‖ = _
    rw [← U.inner_map_map (aliceSample L r) (U.symm v),U.apply_symm_apply]
  simp_rw [he]
  refine (bare_frame L (U.symm v)).trans_eq ?_
  rw [U.symm.norm_map,show ‖v‖ = ‖adjoint W x‖ from norm_star _]

variable {I : Type*} [Fintype I]

theorem rankSum_le (q : I → H) (W : Space (Fin n) →L[ℂ] H)
    (c : ℝ) (hb : ∀ x, ∑ i, ‖inner ℂ (q i) x‖^2 ≤ c * ‖adjoint W x‖^2) :
    (∑ i, rankOne ℂ (q i) (q i)) ≤ c • (W ∘L adjoint W) := by
  rw [ContinuousLinearMap.le_def,isPositive_iff_complex]
  intro x
  have he (i : I) : inner ℂ ((rankOne ℂ (q i) (q i)) x) x =
      ((‖inner ℂ (q i) x‖^2 : ℝ) : ℂ) := by
    rw [rankOne_apply,inner_smul_left, mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hw : inner ℂ ((W ∘L adjoint W) x) x = ((‖adjoint W x‖^2 : ℝ) : ℂ) := by
    rw [comp_apply,← adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  let T := c • (W ∘L adjoint W) - ∑ i, rankOne ℂ (q i) (q i)
  have heq : inner ℂ (T x) x =
      ((c * ‖adjoint W x‖^2 - ∑ i, ‖inner ℂ (q i) x‖^2 : ℝ) : ℂ) := by
    change inner ℂ (((c:ℂ) • ((W ∘L adjoint W) x)) - (∑ i, rankOne ℂ (q i) (q i)) x) x = _
    rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,hw,sum_apply,
      sum_inner,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul]
    simp_rw [he]
  change ((inner ℂ (T x) x).re : ℂ) = inner ℂ (T x) x ∧ 0 ≤ (inner ℂ (T x) x).re
  rw [heq,Complex.ofReal_re]
  exact ⟨rfl,sub_nonneg.mpr (hb x)⟩

theorem filtered_frame {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (L : Levels m →L[ℂ] Levels m) (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n))
    (y : Outcome n) :
    let f := fun r => bobFilter hn hΛ hR y (star (U (aliceSample L r)))
    (∑ r : Words n m, rankOne ℂ (f r) (f r)) ≤
      ((‖L‖^2)^n * (R/4)) • operator (eveMarginal n Λ) := by
  rw [← smul_smul]
  exact (rankSum_le _ _ _ (rotated_frame L U (bobFilter hn hΛ hR y))).trans
    (smul_le_smul_of_nonneg_left (bobFilter_domination hΛ hn hR y) (by positivity))

end CVQKD.Discrete
