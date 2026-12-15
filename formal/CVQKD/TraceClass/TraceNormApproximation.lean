import CVQKD.TraceClass.TraceNormMap

/-! Finite sums of square-root columns approximate every positive trace-class
operator in the new trace norm. This uses the existing basis-independent
positive trace and Bessel's inequality, with no compact spectral theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def rankOneHermitian (x : H) : HermitianTC H :=
  ofPositive (rankOneTC x x) (isPositive_rankOne_self x)

@[simp] theorem rankOneHermitian_operator (x : H) : operator (rankOneHermitian x) = rankOne ℂ x x := rfl

theorem rankOneHermitian_positive (x : H) : Positive (rankOneHermitian x) := isPositive_rankOne_self x

@[simp] theorem rankOneHermitian_trace (x : H) : realTrace (rankOneHermitian x) = ‖x‖ ^ 2 := by
  change (trace (rankOneTC x x)).re = _
  rw [trace_rankOneTC]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

@[simp] theorem rankOneHermitian_norm (x : H) : ‖rankOneHermitian x‖ = ‖x‖ ^ 2 := by
  change traceNorm (rankOneHermitian x) = _
  rw [(rankOneHermitian_positive x).traceNorm_eq, rankOneHermitian_trace]

variable {ι : Type*}

def columnApprox (b : HilbertBasis ι ℂ H) (T : HermitianTC H) (s : Finset ι) : HermitianTC H :=
  ∑ i ∈ s, rankOneHermitian (CFC.sqrt (operator T) (b i))

theorem columnApprox_positive (b : HilbertBasis ι ℂ H) (T : HermitianTC H) (s : Finset ι) :
    Positive (columnApprox b T s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [columnApprox, Finset.sum_empty] using positive_zero (H := H)
  | @insert i s hi ih =>
    rw [columnApprox, Finset.sum_insert hi]
    exact (rankOneHermitian_positive _).add ih

theorem columnApprox_trace (b : HilbertBasis ι ℂ H) (T : HermitianTC H) (s : Finset ι) :
    realTrace (columnApprox b T s) = ∑ i ∈ s, ‖CFC.sqrt (operator T) (b i)‖ ^ 2 := by
  simp only [columnApprox, map_sum, rankOneHermitian_trace]

theorem columnApprox_diagonal (b : HilbertBasis ι ℂ H) {T : HermitianTC H} (hT : Positive T)
    (s : Finset ι) (x : H) :
    (inner ℂ x (operator (columnApprox b T s) x)).re =
      ∑ i ∈ s, ‖inner ℂ (b i) (CFC.sqrt (operator T) x)‖ ^ 2 := by
  simp only [columnApprox, map_sum, sum_apply, inner_sum, Complex.re_sum,
    rankOneHermitian_operator]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_right_rankOne_apply, ← inner_conj_symm x (CFC.sqrt (operator T) (b i)),
    mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  congr 2
  rw [← adjoint_inner_right, positive_sqrt_adjoint hT]

theorem columnApprox_residual_positive (b : HilbertBasis ι ℂ H)
    {T : HermitianTC H} (hT : Positive T) (s : Finset ι) : Positive (T - columnApprox b T s) := by
  apply isPositive_def'.mpr
  refine ⟨operator_adjoint _, ?_⟩
  intro x
  change 0 ≤ (inner ℂ (operator (T - columnApprox b T s) x) x).re
  have hre : (inner ℂ (operator (T - columnApprox b T s) x) x).re =
      (inner ℂ x (operator (T - columnApprox b T s) x)).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [hre, map_sub, sub_apply, inner_sub_right, Complex.sub_re,
    columnApprox_diagonal b hT, positive_sqrt_diagonal hT]
  exact sub_nonneg.mpr (b.orthonormal.sum_inner_products_le _)

theorem columnApprox_error (b : HilbertBasis ι ℂ H) {T : HermitianTC H} (hT : Positive T)
    (s : Finset ι) :
    ‖T - columnApprox b T s‖ = realTrace T - ∑ i ∈ s, ‖CFC.sqrt (operator T) (b i)‖ ^ 2 := by
  change traceNorm (T - columnApprox b T s) = _
  rw [(columnApprox_residual_positive b hT s).traceNorm_eq, map_sub, columnApprox_trace]

theorem positive_hasSum_sqrt_columns (b : HilbertBasis ι ℂ H)
    {T : HermitianTC H} (hT : Positive T) :
    HasSum (fun i => ‖CFC.sqrt (operator T) (b i)‖ ^ 2) (realTrace T) := by
  have hfin := (positive_mem_iff hT).mp (operator_mem T)
  have he := positiveOperatorTrace_eq_basis b hT
  simp_rw [positive_sqrt_diagonal hT] at he
  have hs := ENNReal.summable_toReal (he ▸ hfin)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  convert hs.hasSum using 1
  rw [positive_trace _ hT, he,
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem columnApprox_tendsto (b : HilbertBasis ι ℂ H) {T : HermitianTC H} (hT : Positive T) :
    Tendsto (columnApprox b T) atTop (nhds T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (positive_hasSum_sqrt_columns b hT).const_sub (realTrace T)
  simpa only [sub_self, ← columnApprox_error b hT, norm_sub_rev,
    SummationFilter.unconditional] using h

theorem exists_columnApprox (b : HilbertBasis ι ℂ H) {T : HermitianTC H} (hT : Positive T)
    {ε : ℝ} (hε : 0 < ε) : ∃ s : Finset ι, ‖T - columnApprox b T s‖ < ε := by
  have h := (columnApprox_tendsto b hT).eventually (Metric.ball_mem_nhds T hε)
  obtain ⟨s, hs⟩ := h.exists
  exact ⟨s, by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hs⟩

end CVQKD.TraceClass.HermitianTC
