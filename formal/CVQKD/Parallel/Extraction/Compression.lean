import CVQKD.Parallel.Extraction.Maps
import CVQKD.TraceClass.TraceNormCharacterization

/-! Common finite compressions in the genuine trace norm. Limits are taken
at already-existing operators; no completeness of HermitianTC is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

/-- One common finite compression approximates every member of a finite
family, including indefinite Hermitian blocks. E need not be separable. -/
theorem exists_common_finiteCompression (T : J → HermitianTC E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E), ∀ j,
      ‖T j - sandwichMap U.toContinuousLinearMap
        (sandwichMap U.toContinuousLinearMap.adjoint (T j))‖ < ε := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
  choose A B hA hB hT using fun j => positive_decomposition (T j)
  choose s hs using fun j => exists_columnApprox b (hA j) (by linarith : 0 < ε / 4)
  choose t ht using fun j => exists_columnApprox b (hB j) (by linarith : 0 < ε / 4)
  let v := fun j i => CFC.sqrt (operator (A j)) (b i)
  let w := fun j i => CFC.sqrt (operator (B j)) (b i)
  let vectors : Finset E := Finset.univ.biUnion (fun j => (s j).image (v j) ∪ (t j).image (w j))
  obtain ⟨m, U, hU⟩ := exists_finiteIsometry_containing vectors
  have hv (j : J) (i : ι) (hi : i ∈ s j) : ∃ y, U y = v j i := by
    apply hU
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
  have hw (j : J) (i : ι) (hi : i ∈ t j) : ∃ y, U y = w j i := by
    apply hU
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
  have hfixRank (x : E) (hx : ∃ y, U y = x) :
      sandwichMap U.toContinuousLinearMap
        (sandwichMap U.toContinuousLinearMap.adjoint (rankOneHermitian x)) = rankOneHermitian x := by
    obtain ⟨y, rfl⟩ := hx
    have hr := sandwichMap_rankOneHermitian U.toContinuousLinearMap y
    change sandwichMap U.toContinuousLinearMap (rankOneHermitian y) = rankOneHermitian (U y) at hr
    rw [← hr, sandwichMap_adjoint_isometry]
  let R := fun j => columnApprox b (A j) (s j) - columnApprox b (B j) (t j)
  have hfix (j : J) : sandwichMap U.toContinuousLinearMap
      (sandwichMap U.toContinuousLinearMap.adjoint (R j)) = R j := by
    dsimp [R, columnApprox]
    simp only [map_sub, map_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      exact hfixRank (v j i) (hv j i hi)
    · apply Finset.sum_congr rfl
      intro i hi
      exact hfixRank (w j i) (hw j i hi)
  have happrox (j : J) : ‖T j - R j‖ < ε / 2 := by
    rw [hT j]
    have he : A j - B j - R j =
        (A j - columnApprox b (A j) (s j)) - (B j - columnApprox b (B j) (t j)) := by
      dsimp [R]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans_lt (by linarith [hs j, ht j])
  have hcontract (Q : HermitianTC E) :
      ‖sandwichMap U.toContinuousLinearMap (sandwichMap U.toContinuousLinearMap.adjoint Q)‖ ≤ ‖Q‖ := by
    rw [sandwichMap_isometry_norm]
    exact sandwichMap_contraction _ (by simpa using isometry_norm_le U) Q
  refine ⟨m, U, ?_⟩
  intro j
  have he : T j - sandwichMap U.toContinuousLinearMap
      (sandwichMap U.toContinuousLinearMap.adjoint (T j)) =
      (T j - R j) - sandwichMap U.toContinuousLinearMap
        (sandwichMap U.toContinuousLinearMap.adjoint (T j - R j)) := by
    rw [map_sub, map_sub, hfix j]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans_lt (by
    have hc := hcontract (T j - R j)
    linarith [happrox j])

/-- Arbitrarily accurate common compression in the integrated finite-block
trace norm, valid also for the empty family. -/
theorem exists_common_finiteCompression_blockNorm (T : J → HermitianTC E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E),
      blockNorm (fun j => T j - sandwichMap U.toContinuousLinearMap
        (sandwichMap U.toContinuousLinearMap.adjoint (T j))) < ε := by
  let δ := ε / ((Fintype.card J : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨m, U, hU⟩ := exists_common_finiteCompression T hδ
  refine ⟨m, U, ?_⟩
  calc
    _ ≤ (Fintype.card J : ℝ) * δ := by
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hU j).le)
      simpa only [blockNorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
    _ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < (Fintype.card J : ℝ) + 1)).mpr
      nlinarith

/-- Compression does not increase the positive trace. -/
theorem compression_trace_le {m : ℕ} (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E)
    {T : HermitianTC E} (hT : Positive T) :
    realTrace (sandwichMap U.toContinuousLinearMap.adjoint T) ≤ realTrace T := by
  have hn := sandwichMap_contraction U.toContinuousLinearMap.adjoint
    (by simpa using isometry_norm_le U) T
  change traceNorm _ ≤ traceNorm _ at hn
  rw [(sandwichMap_positive _ hT).traceNorm_eq, hT.traceNorm_eq] at hn
  exact hn

/-- Positivity and domination survive the very same compression. -/
theorem compression_domination {m : ℕ} (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E)
    {T S : HermitianTC E} (h : Positive (S - T)) :
    Positive (sandwichMap U.toContinuousLinearMap.adjoint S -
      sandwichMap U.toContinuousLinearMap.adjoint T) := by
  rw [← map_sub]
  exact sandwichMap_positive _ h

end CVQKD.Parallel.Extraction
