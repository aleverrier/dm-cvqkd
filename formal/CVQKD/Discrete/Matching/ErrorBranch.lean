import CVQKD.Discrete.Protocol.Protocol
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete


variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]

/-- The diagonal raw branch is a proof device. No comparison of the
private strings is added to the protocol. -/
def matching (ρ : Z × Z → HermitianTC E) := copyKey (fun z => ρ (z,z))

omit [SeparableSpace E] in
theorem matching_cost (ρ : Z × Z → HermitianTC E) (hp : ∀ i, Positive (ρ i)) :
    blockNorm (fun i => ρ i - matching ρ i) = mismatchMass ρ := by
  rw [blockNorm,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a = b
  · simp [matching,copyKey,h]
  · simp only [matching,copyKey,h,if_false,sub_zero]
    exact (hp (a,b)).traceNorm_eq

omit [SeparableSpace E] [DecidableEq Key] [Nonempty Key] in
theorem block_marginal_le (ρ σ : Key × Key → HermitianTC E) :
    blockNorm (fun b => bobMarginal ρ b - bobMarginal σ b) ≤
      blockNorm (fun i => ρ i - σ i) := by
  unfold blockNorm bobMarginal
  simp_rw [← Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun a b => ‖ρ (a,b) - σ (a,b)‖)]
  exact Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)

omit [SeparableSpace E] in
theorem ideal_distance (ρ σ : Key × Key → HermitianTC E) :
    ‖diagonalAssembly (correlatedIdeal ρ) - diagonalAssembly (correlatedIdeal σ)‖ ≤
      blockNorm (fun i => ρ i - σ i) := by
  rw [← diagonalAssembly_sub,correlatedIdeal,correlatedIdeal,← copyKey_sub,
    copyKey_norm,← uniformKey_sub,diagonalAssembly_norm]
  exact (uniformKey_blockNorm_le _).trans (block_marginal_le ρ σ)

omit [SeparableSpace E] [DecidableEq Z] in
theorem pair_distance (h : Z → Key) (ρ σ : Z × Z → HermitianTC E) :
    (1/2:ℝ) * ‖diagonalAssembly (pairHash h ρ) - diagonalAssembly (correlatedIdeal (pairHash h ρ))‖ ≤
      (1/2:ℝ) * ‖diagonalAssembly (pairHash h σ) - diagonalAssembly (correlatedIdeal (pairHash h σ))‖ +
      blockNorm (fun i => ρ i - σ i) := by
  have hc : blockNorm (fun i => pairHash h ρ i - pairHash h σ i) ≤
      blockNorm (fun i => ρ i - σ i) := by
    unfold pairHash
    rw [← pushforward_sub]
    exact pushforward_blockNorm_le _ _
  have hid := (ideal_distance (pairHash h ρ) (pairHash h σ)).trans hc
  have hd : ‖diagonalAssembly (pairHash h ρ) - diagonalAssembly (pairHash h σ)‖ ≤
      blockNorm (fun i => ρ i - σ i) := by
    rw [← diagonalAssembly_sub,diagonalAssembly_norm]
    exact hc
  rw [norm_sub_rev] at hid
  linarith [norm_sub_le_norm_sub_add_norm_sub (diagonalAssembly (pairHash h ρ))
    (diagonalAssembly (pairHash h σ)) (diagonalAssembly (correlatedIdeal (pairHash h ρ))),
    norm_sub_le_norm_sub_add_norm_sub (diagonalAssembly (pairHash h σ))
      (diagonalAssembly (correlatedIdeal (pairHash h σ))) (diagonalAssembly (correlatedIdeal (pairHash h ρ)))]

omit [SeparableSpace E] in
theorem mismatch_once (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → Key)
    (ρ : Z × Z → HermitianTC E) (hρ : ∀ i, Positive (ρ i)) :
    (1/2:ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤
      mismatchMass ρ + secrecyDefect p h (bobMarginal (matching ρ)) := by
  have hg (i : Z × Z) : Positive (matching ρ i) := by
    unfold matching copyKey
    split
    · exact hρ _
    · exact positive_zero
  have hm : mismatchMass (matching ρ) = 0 := by
    unfold mismatchMass
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : a = b <;> simp [h,matching,copyKey]
  have hx := (publicJoint_distance_le p hp h _ hg).trans
    (add_le_add (publicMismatchMass_le p hp h _ hg) le_rfl)
  rw [hm,zero_add,publicJoint_distance_formula p hp] at hx
  rw [publicJoint_distance_formula p hp,add_comm]
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (pair_distance (h i) ρ (matching ρ)) (hp.1 i))) ?_
  simp only [mul_add, Finset.sum_add_distrib,← Finset.sum_mul,hp.2,one_mul,matching_cost ρ hρ]
  exact add_le_add hx le_rfl

end CVQKD.Discrete
