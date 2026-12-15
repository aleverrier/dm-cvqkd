import CVQKD.Security.FiniteKeys

/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def pairHash (h : Z → K) (ρ : Z × Z → HermitianTC E) : K × K → HermitianTC E :=
  pushforward (fun zz => (h zz.1, h zz.2)) ρ

omit [Fintype K] [DecidableEq Z] in
theorem pairHash_positive (h : Z → K) (ρ : Z × Z → HermitianTC E)
    (hρ : ∀ zz, Positive (ρ zz)) (ab : K × K) : Positive (pairHash h ρ ab) :=
  pushforward_positive _ _ hρ ab

omit [DecidableEq Z] in
/-- Actual Bob marginal after hashing both actual raw strings. -/
theorem bobMarginal_pairHash (h : Z → K) (ρ : Z × Z → HermitianTC E) :
    bobMarginal (pairHash h ρ) = pushforward h (bobMarginal ρ) := by
  funext b
  calc
    _ = ∑ zz, if h zz.2 = b then ρ zz else 0 := by
      change (∑ a, ∑ zz, if (h zz.1, h zz.2) = (a,b) then ρ zz else 0) = _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro zz _
      simp only [Prod.mk.injEq]
      by_cases hb : h zz.2 = b <;> simp [hb]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      change (∑ z, ∑ a, if h z = b then ρ (a,z) else 0) =
        ∑ z, if h z = b then ∑ a, ρ (a,z) else 0
      apply Finset.sum_congr rfl
      intro z _
      by_cases hb : h z = b <;> simp [hb]

omit [DecidableEq Z] in
/-- Finite deterministic postprocessing transports actual weighted probabilities. -/
theorem weighted_pushforward_trace (h : Z → K) (ρ : Z → HermitianTC E) (c : K → ℝ) :
    (∑ k, c k * realTrace (pushforward h ρ k)) = ∑ z, c (h z) * realTrace (ρ z) := by
  simp only [pushforward, map_sum, Finset.mul_sum, apply_ite realTrace, map_zero,
    mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem mismatchMass_eq_weightedTrace (ρ : K × K → HermitianTC E) :
    mismatchMass ρ = ∑ ab, (if ab.1 = ab.2 then 0 else 1) * realTrace (ρ ab) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mismatchMass, ite_mul, zero_mul, one_mul]

omit [DecidableEq Z] in
/-- Exact final-mismatch probability, including collisions of unequal raw strings. -/
theorem mismatchMass_pairHash (h : Z → K) (ρ : Z × Z → HermitianTC E) :
    mismatchMass (pairHash h ρ) =
      ∑ z, ∑ a, if h a = h z then 0 else realTrace (ρ (a,z)) := by
  rw [mismatchMass_eq_weightedTrace, pairHash, weighted_pushforward_trace,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ite_mul, zero_mul, one_mul]

/-- The probabilistic mismatch interface, not merely a pointwise implication. -/
theorem mismatchMass_pairHash_le (h : Z → K) (ρ : Z × Z → HermitianTC E)
    (hρ : ∀ zz, Positive (ρ zz)) : mismatchMass (pairHash h ρ) ≤ mismatchMass ρ := by
  rw [mismatchMass_pairHash, mismatchMass]
  apply Finset.sum_le_sum
  intro z _
  apply Finset.sum_le_sum
  intro a _
  by_cases haz : a = z
  · subst a
    simp
  · by_cases hh : h a = h z
    · simpa only [hh, haz, if_true, if_false] using (hρ (a,z)).trace_nonneg
    · simp [hh, haz]

/-- Actual independent public PA seed and the two separately computed keys. -/
def publicJointBlocks (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    F × (K × K) → HermitianTC E :=
  fun fab => p fab.1 • pairHash (h fab.1) ρ fab.2

def publicJointIdealBlocks (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    F × (K × K) → HermitianTC E :=
  fun fab => p fab.1 • correlatedIdeal (pairHash (h fab.1) ρ) fab.2

def publicJointState (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    HermitianTC (Blocks (F × (K × K)) E) := diagonalAssembly (publicJointBlocks p h ρ)

def publicJointIdeal (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    HermitianTC (Blocks (F × (K × K)) E) := diagonalAssembly (publicJointIdealBlocks p h ρ)

def publicMismatchMass (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) : ℝ :=
  ∑ f, p f * mismatchMass (pairHash (h f) ρ)

/-- Marginalisation on actual cq output blocks, retaining the public seed and E. -/
def bobPublicMarginal (T : HermitianTC (Blocks (F × (K × K)) E)) :
    HermitianTC (Blocks (F × K) E) :=
  diagonalAssembly (fun fb => ∑ a, diagonalBlock (fb.1,(a,fb.2)) T)

omit [DecidableEq Z] in
/-- The literal existing public-seed Bob state is recovered, with no premise
postulating equality of two independently supplied marginals. -/
theorem publicJoint_bob_marginal (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → HermitianTC E) :
    bobPublicMarginal (publicJointState p h ρ) = publicSeedState p h (bobMarginal ρ) := by
  unfold bobPublicMarginal publicJointState publicSeedState
  congr 1
  funext fb
  simp only [diagonalBlock_diagonalAssembly, publicJointBlocks, ← Finset.smul_sum]
  congr 1
  exact congrFun (bobMarginal_pairHash (h fb.1) ρ) fb.2

omit [Fintype F] [DecidableEq Z] in
/-- The ideal contains the actual retained marginal, and one uniform correlated
pair. It does not use the Gaussian reference or two independent uniform keys. -/
theorem publicJointIdealBlocks_actual_marginal (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → HermitianTC E) (f : F) (a b : K) :
    publicJointIdealBlocks p h ρ (f,(a,b)) =
      if a = b then p f • ((Fintype.card K : ℝ)⁻¹ • ∑ zz, ρ zz) else 0 := by
  simp only [publicJointIdealBlocks, correlatedIdeal_apply, pairHash, sum_pushforward]
  split_ifs <;> simp

omit [DecidableEq Z] in
/-- This is the trace of the actual unequal-key blocks, hence an unconditional
subnormalised probability, with the independent seed included. -/
theorem publicMismatchMass_eq_blocks (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → HermitianTC E) :
    publicMismatchMass p h ρ =
      ∑ f, ∑ b, ∑ a, if a = b then 0 else realTrace (publicJointBlocks p h ρ (f,(a,b))) := by
  simp only [publicMismatchMass, mismatchMass, publicJointBlocks, map_smul,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

theorem publicMismatchMass_le (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E)
    (hρ : ∀ zz, Positive (ρ zz)) : publicMismatchMass p h ρ ≤ mismatchMass ρ := by
  calc
    _ ≤ ∑ f, p f * mismatchMass ρ :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left
        (mismatchMass_pairHash_le (h f) ρ hρ) (hp.1 f))
    _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]

omit [DecidableEq Z] in
theorem publicJoint_distance_formula (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ =
      ∑ f, p f * ((1 / 2 : ℝ) * ‖diagonalAssembly (pairHash (h f) ρ) -
        diagonalAssembly (correlatedIdeal (pairHash (h f) ρ))‖) := by
  simp only [publicJointState, publicJointIdeal, ← diagonalAssembly_sub,
    diagonalAssembly_norm, publicJointBlocks, publicJointIdealBlocks,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (hp.1 _), Fintype.sum_prod_type,
    ← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

omit [DecidableEq Z] in
/-- Joint public-key security for the actual common hash and full retained Q. -/
theorem publicJoint_distance_le (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) (hρ : ∀ zz, Positive (ρ zz)) :
    (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤
      publicMismatchMass p h ρ + secrecyDefect p h (bobMarginal ρ) := by
  rw [publicJoint_distance_formula p hp]
  calc
    _ ≤ ∑ f, p f * (mismatchMass (pairHash (h f) ρ) +
        keyDefect (bobMarginal (pairHash (h f) ρ))) :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left
        (joint_distance_le _ (pairHash_positive (h f) ρ hρ)) (hp.1 f))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, bobMarginal_pairHash,
        publicMismatchMass, secrecyDefect]

end CVQKD.Security
