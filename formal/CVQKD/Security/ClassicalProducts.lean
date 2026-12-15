import CVQKD.Security.PublicKeys

/-! Exact regrouping of finite classical transcript blocks. These are norm
and operator equalities; no public message is removed or charged a factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {J C Z K F E : Type*} [Fintype J] [Fintype C] [Fintype Z]
  [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem assembly_zero : diagonalAssembly (fun _ : C => (0 : HermitianTC E)) = 0 := by
  simp only [diagonalAssembly, map_zero, Finset.sum_const_zero]

theorem assembly_smul (a : ℝ) (ρ : C → HermitianTC E) :
    diagonalAssembly (fun c => a • ρ c) = a • diagonalAssembly ρ := by
  simpa only [diagonalAssemblyCLM_apply, Pi.smul_def] using
    (map_smul (diagonalAssemblyCLM (J := C) (E := E)) a ρ)

theorem assembly_sum (ρ : Z → C → HermitianTC E) :
    diagonalAssembly (fun c => ∑ z, ρ z c) = ∑ z, diagonalAssembly (ρ z) := by
  have he : (fun c => ∑ z, ρ z c) = ∑ z, ρ z := by
    funext c
    simp only [Finset.sum_apply]
  rw [he]
  simpa only [diagonalAssemblyCLM_apply] using
    (map_sum (diagonalAssemblyCLM (J := C) (E := E)) ρ Finset.univ)

omit [Fintype K] in
theorem assembly_pushforward (h : Z → K) (ρ : Z → C → HermitianTC E) (k : K) :
    pushforward h (fun z => diagonalAssembly (ρ z)) k =
      diagonalAssembly (fun c => pushforward h (fun z => ρ z c) k) := by
  have he (z : Z) : (if h z = k then diagonalAssembly (ρ z) else 0) =
      diagonalAssembly (fun c => if h z = k then ρ z c else 0) := by
    by_cases hz : h z = k <;> simp [hz, assembly_zero]
  unfold pushforward
  simp_rw [he]
  rw [← assembly_sum]

omit [Fintype K] in
theorem assembly_pairHash (h : Z → K) (ρ : Z × Z → C → HermitianTC E) (ab : K × K) :
    pairHash h (fun zz => diagonalAssembly (ρ zz)) ab =
      diagonalAssembly (fun c => pairHash h (fun zz => ρ zz c) ab) :=
  assembly_pushforward _ ρ ab

omit [Fintype F] [Fintype K] in
theorem publicJointBlocks_assembled (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) (fab : F × (K × K)) :
    publicJointBlocks p h (fun zz => diagonalAssembly (ρ zz)) fab =
      diagonalAssembly (fun c => publicJointBlocks p h (fun zz => ρ zz c) fab) := by
  unfold publicJointBlocks
  rw [assembly_pairHash, ← assembly_smul]

omit [Fintype F] in
theorem publicJointIdealBlocks_assembled (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) (fab : F × (K × K)) :
    publicJointIdealBlocks p h (fun zz => diagonalAssembly (ρ zz)) fab =
      diagonalAssembly (fun c => publicJointIdealBlocks p h (fun zz => ρ zz c) fab) := by
  rcases fab with ⟨f,a,b⟩
  simp_rw [publicJointIdealBlocks_actual_marginal]
  by_cases hab : a = b
  · simp only [hab, ite_true]
    rw [← assembly_sum, ← assembly_smul, ← assembly_smul]
  · simp [hab, assembly_zero]

/-- The product and nested classical register presentations have identical
actual trace norms, including arbitrary Hermitian differences. -/
theorem classicalProduct_distance (ρ σ : J → C → HermitianTC E) :
    ‖diagonalAssembly (fun jc : J × C => ρ jc.1 jc.2) -
        diagonalAssembly (fun jc : J × C => σ jc.1 jc.2)‖ =
      ‖diagonalAssembly (fun j => diagonalAssembly (ρ j)) -
        diagonalAssembly (fun j => diagonalAssembly (σ j))‖ := by
  simp only [← diagonalAssembly_sub, diagonalAssembly_norm, Fintype.sum_prod_type]

theorem classicalProduct_trace (ρ : J → C → HermitianTC E) :
    realTrace (diagonalAssembly (fun jc : J × C => ρ jc.1 jc.2)) =
      realTrace (diagonalAssembly (fun j => diagonalAssembly (ρ j))) := by
  simp only [diagonalAssembly_trace, Fintype.sum_prod_type]

/-- Full-transcript flat cq states agree in norm with the established nested
public-seed/key representation, without any alphabet-size factor. -/
theorem publicJoint_transcript_distance (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) :
    ‖diagonalAssembly (fun jc : (F × (K × K)) × C =>
        publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1) -
      diagonalAssembly (fun jc : (F × (K × K)) × C =>
        publicJointIdealBlocks p h (fun zz => ρ zz jc.2) jc.1)‖ =
      ‖publicJointState p h (fun zz => diagonalAssembly (ρ zz)) -
        publicJointIdeal p h (fun zz => diagonalAssembly (ρ zz))‖ := by
  rw [classicalProduct_distance
    (fun j c => publicJointBlocks p h (fun zz => ρ zz c) j)
    (fun j c => publicJointIdealBlocks p h (fun zz => ρ zz c) j)]
  simp only [← publicJointBlocks_assembled, ← publicJointIdealBlocks_assembled,
    publicJointState, publicJointIdeal]

/-- Summing Alice's literal flat blocks is exactly the nested Bob marginal. -/
theorem publicJoint_transcript_bobMarginal (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) :
    diagonalAssembly (fun fb : F × K => diagonalAssembly (fun c =>
      ∑ a, diagonalBlock ((fb.1,(a,fb.2)),c)
        (diagonalAssembly (fun jc : (F × (K × K)) × C =>
          publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1)))) =
      bobPublicMarginal (publicJointState p h (fun zz => diagonalAssembly (ρ zz))) := by
  simp only [bobPublicMarginal, publicJointState, diagonalBlock_diagonalAssembly,
    publicJointBlocks_assembled]
  congr 1
  funext fb
  exact assembly_sum _

/-- Actual unequal-key probability in the flat transcript representation. -/
theorem publicJoint_transcript_mismatch (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) :
    (∑ jc : (F × (K × K)) × C, if jc.1.2.1 = jc.1.2.2 then 0 else
      realTrace (publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1)) =
      publicMismatchMass p h (fun zz => diagonalAssembly (ρ zz)) := by
  rw [publicMismatchMass_eq_blocks]
  simp only [Fintype.sum_prod_type, publicJointBlocks_assembled, diagonalAssembly_trace]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : a = b <;> simp [hab]

/-- The flat transcript presentation retains exactly the original mass. -/
theorem publicJoint_transcript_trace (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) :
    realTrace (diagonalAssembly (fun jc : (F × (K × K)) × C =>
      publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1)) =
      realTrace (publicJointState p h (fun zz => diagonalAssembly (ρ zz))) := by
  simp only [publicJointState, publicJointBlocks_assembled,
    diagonalAssembly_trace, Fintype.sum_prod_type]

end CVQKD.Security
