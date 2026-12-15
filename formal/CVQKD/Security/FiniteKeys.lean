import CVQKD.Parallel.Extraction.PublicBlocks

/-! Actual finite classical key blocks with arbitrary retained quantum data.
The copying operation is only an ideal comparison, never Alice's implementation.
The norm is the existing unhalved Hermitian trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {K E : Type*} [Fintype K] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Discard Alice's classical key and retain Bob's key and the complete Q block. -/
def bobMarginal (ρ : K × K → HermitianTC E) (b : K) : HermitianTC E :=
  ∑ a, ρ (a,b)

/-- Proof-only copying of Bob's classical key into Alice's register. -/
def copyKey (ω : K → HermitianTC E) (ab : K × K) : HermitianTC E :=
  if ab.1 = ab.2 then ω ab.2 else 0

/-- The actual subnormalised probability mass of unequal final keys. -/
def mismatchMass (ρ : K × K → HermitianTC E) : ℝ :=
  ∑ b, ∑ a, if a = b then 0 else realTrace (ρ (a,b))

/-- A perfectly correlated uniform key pair with the ACTUAL retained marginal. -/
def correlatedIdeal (ρ : K × K → HermitianTC E) : K × K → HermitianTC E :=
  copyKey (uniformKey (bobMarginal ρ))

def offColumn (ρ : K × K → HermitianTC E) (b : K) : HermitianTC E :=
  ∑ a, if a = b then 0 else ρ (a,b)

omit [CompleteSpace E] in
theorem bobMarginal_eq_diagonal_add (ρ : K × K → HermitianTC E) (b : K) :
    bobMarginal ρ b = ρ (b,b) + offColumn ρ b := by
  have h : (∑ a, ρ (a,b)) =
      (∑ a, if a = b then ρ (a,b) else 0) +
        (∑ a, if a = b then 0 else ρ (a,b)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, bobMarginal, offColumn] using h

omit [CompleteSpace E] in
theorem offColumn_positive (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) (b : K) : Positive (offColumn ρ b) := by
  unfold offColumn Positive
  rw [map_sum]
  apply ContinuousLinearMap.isPositive_sum
  intro a _
  split_ifs
  · exact ContinuousLinearMap.isPositive_zero
  · exact hρ (a,b)

theorem offColumn_trace (ρ : K × K → HermitianTC E) (b : K) :
    realTrace (offColumn ρ b) = ∑ a, if a = b then 0 else realTrace (ρ (a,b)) := by
  simp only [offColumn, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

omit [Fintype K] [CompleteSpace E] in
theorem copyKey_sub (ω σ : K → HermitianTC E) :
    copyKey (fun b => ω b - σ b) = fun ab => copyKey ω ab - copyKey σ ab := by
  funext ab
  simp only [copyKey]
  split_ifs <;> simp

/-- Copying preserves the exact norm, for arbitrary Hermitian differences. -/
theorem copyKey_norm (ω : K → HermitianTC E) :
    ‖diagonalAssembly (copyKey ω)‖ = ‖diagonalAssembly ω‖ := by
  rw [diagonalAssembly_norm, diagonalAssembly_norm, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [copyKey, apply_ite norm, norm_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem copyKey_distance (ω σ : K → HermitianTC E) :
    ‖diagonalAssembly (copyKey ω) - diagonalAssembly (copyKey σ)‖ =
      ‖diagonalAssembly ω - diagonalAssembly σ‖ := by
  rw [← diagonalAssembly_sub, ← copyKey_sub, copyKey_norm, diagonalAssembly_sub]

/-- Half the actual finite-block norm of replacing Alice by Bob is exactly
the unequal-key probability. Neither normalisation nor finite Eve is assumed. -/
theorem copy_distance_eq_mismatch (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) :
    (1 / 2 : ℝ) * ‖diagonalAssembly ρ - diagonalAssembly (copyKey (bobMarginal ρ))‖ =
      mismatchMass ρ := by
  have hterm (a b : K) :
      ‖ρ (a,b) - copyKey (bobMarginal ρ) (a,b)‖ =
        (if a = b then realTrace (offColumn ρ b) else 0) +
          (if a = b then 0 else realTrace (ρ (a,b))) := by
    by_cases hab : a = b
    · subst a
      rw [copyKey, if_pos rfl, bobMarginal_eq_diagonal_add]
      simp only [sub_add_cancel_left, norm_neg, ite_true, add_zero]
      exact (offColumn_positive ρ hρ b).traceNorm_eq
    · simp only [copyKey, hab, if_false, sub_zero, zero_add]
      exact (hρ (a,b)).traceNorm_eq
  rw [← diagonalAssembly_sub, diagonalAssembly_norm, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    offColumn_trace, ← two_mul, ← Finset.mul_sum]
  unfold mismatchMass
  ring

omit [DecidableEq K] in
/-- Bob's existing key-defect convention is exactly a half trace distance. -/
theorem keyDefect_eq_distance (ω : K → HermitianTC E) :
    keyDefect ω = (1 / 2 : ℝ) *
      ‖diagonalAssembly ω - diagonalAssembly (uniformKey ω)‖ := by
  rw [← diagonalAssembly_sub, diagonalAssembly_norm]
  rfl

/-- The ideal pair is correlated uniform, and Q is the actual total marginal. -/
theorem correlatedIdeal_apply (ρ : K × K → HermitianTC E) (a b : K) :
    correlatedIdeal ρ (a,b) =
      if a = b then (Fintype.card K : ℝ)⁻¹ • ∑ ab, ρ ab else 0 := by
  simp only [correlatedIdeal, copyKey, uniformKey, bobMarginal, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Literal joint-key security from actual correctness and Bob secrecy. -/
theorem joint_distance_le (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) :
    (1 / 2 : ℝ) * ‖diagonalAssembly ρ - diagonalAssembly (correlatedIdeal ρ)‖ ≤
      mismatchMass ρ + keyDefect (bobMarginal ρ) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (diagonalAssembly ρ)
    (diagonalAssembly (copyKey (bobMarginal ρ))) (diagonalAssembly (correlatedIdeal ρ))
  have hc := copy_distance_eq_mismatch ρ hρ
  have hs : (1 / 2 : ℝ) *
      ‖diagonalAssembly (copyKey (bobMarginal ρ)) - diagonalAssembly (correlatedIdeal ρ)‖ =
      keyDefect (bobMarginal ρ) := by
    rw [correlatedIdeal, copyKey_distance, keyDefect_eq_distance]
  linarith

section Abort
variable {A J : Type*} [Fintype A] [Fintype J]

/-- The sum register is the explicit abort/accept flag. Abort blocks may
retain arbitrary actual transcript/Eve states and have no key values. -/
def withAbort (abort : A → HermitianTC E) (accepted : J → HermitianTC E) :
    HermitianTC (Blocks (A ⊕ J) E) :=
  diagonalAssembly (Sum.elim abort accepted)

/-- Identical actual abort blocks cancel exactly, without conditioning on pass. -/
theorem withAbort_distance (abort : A → HermitianTC E)
    (accepted ideal : J → HermitianTC E) :
    ‖withAbort abort accepted - withAbort abort ideal‖ =
      ‖diagonalAssembly accepted - diagonalAssembly ideal‖ := by
  simp only [withAbort, ← diagonalAssembly_sub, diagonalAssembly_norm,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_self, norm_zero,
    Finset.sum_const_zero, zero_add]

end Abort
end CVQKD.Security
