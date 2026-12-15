import CVQKD.Parallel.Extraction.Blocks

/-! Common linear quantum maps and finite substochastic classical processing. -/
noncomputable section
open scoped BigOperators
namespace CVQKD.Parallel.Extraction
variable {Z K F V W : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [Fintype K] in
theorem pushforward_map (Φ : V →ₗ[ℝ] W) (h : Z → K) (x : Z → V) (k : K) :
    pushforward h (fun z => Φ (x z)) k = Φ (pushforward h x k) := by
  simp only [pushforward, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp

omit [DecidableEq K] in
theorem centered_map (Φ : V →ₗ[ℝ] W) (x : K → V) (k : K) :
    centered (fun k => Φ (x k)) k = Φ (centered x k) := by
  simp only [centered, uniformKey, map_sub, map_smul, map_sum]

theorem secrecyDefect_isometry (Φ : V →ₗ[ℝ] W) (hΦ : ∀ x, ‖Φ x‖ = ‖x‖)
    (p : F → ℝ) (h : F → Z → K) (x : Z → V) :
    secrecyDefect p h (fun z => Φ (x z)) = secrecyDefect p h x := by
  rw [secrecyDefect_eq, secrecyDefect_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have he : pushforward (h f) (fun z => Φ (x z)) k -
      (Fintype.card K : ℝ)⁻¹ • ∑ z, Φ (x z) =
      Φ (pushforward (h f) x k - (Fintype.card K : ℝ)⁻¹ • ∑ z, x z) := by
    rw [pushforward_map, map_sub, map_smul, map_sum]
  rw [he, hΦ]

/-- A finite classical transition; row sums below one include acceptance. -/
def classicalMap (q : Z → K → ℝ) (x : Z → V) (k : K) : V :=
  ∑ z, q z k • x z

omit [Fintype K] [DecidableEq K] in
theorem classicalMap_sub (q : Z → K → ℝ) (x y : Z → V) :
    classicalMap q (fun z => x z - y z) =
      fun k => classicalMap q x k - classicalMap q y k := by
  funext k
  simp only [classicalMap, smul_sub, Finset.sum_sub_distrib]

omit [DecidableEq K] in
/-- Contractivity is proved for arbitrary Hermitian differences, without
positivity or normalization hypotheses on the input. -/
theorem classicalMap_blockNorm_le (q : Z → K → ℝ)
    (hq : ∀ z k, 0 ≤ q z k) (ht : ∀ z, ∑ k, q z k ≤ 1) (x : Z → V) :
    blockNorm (classicalMap q x) ≤ blockNorm x := by
  calc
    _ ≤ ∑ k, ∑ z, ‖q z k • x z‖ := Finset.sum_le_sum (fun k _ => norm_sum_le _ _)
    _ = ∑ z, (∑ k, q z k) * ‖x z‖ := by
      simp only [norm_smul, Real.norm_of_nonneg (hq _ _)]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ z, ‖x z‖ := Finset.sum_le_sum (fun z _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ht z) (norm_nonneg _))
    _ = _ := rfl

/-- A common classical transition before hashing preserves the exact unit
coefficient on the pre-processing unhalved approximation error. -/
theorem secrecyDefect_after_classicalMap_approximation
    {U : Type*} [Fintype U] [Nonempty K]
    (q : U → Z → ℝ) (hq : ∀ u z, 0 ≤ q u z) (ht : ∀ u, ∑ z, q u z ≤ 1)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (x y : U → V) :
    secrecyDefect p h (classicalMap q x) ≤ secrecyDefect p h (classicalMap q y) +
      blockNorm (fun u => x u - y u) := by
  have ha := secrecyDefect_approximation p hp h (classicalMap q x) (classicalMap q y)
  rw [← classicalMap_sub] at ha
  exact ha.trans (add_le_add le_rfl (classicalMap_blockNorm_le q hq ht _))


/-- A common contractive linear quantum map preserves the pre-hashing
approximation budget. Positivity or channel assumptions can establish hΦ
using the project's existing Hermitian trace-norm contraction interface. -/
theorem secrecyDefect_after_map_approximation [Nonempty K]
    (Φ : V →ₗ[ℝ] W) (hΦ : ∀ v, ‖Φ v‖ ≤ ‖v‖)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (x y : Z → V) :
    secrecyDefect p h (fun z => Φ (x z)) ≤ secrecyDefect p h (fun z => Φ (y z)) +
      blockNorm (fun z => x z - y z) := by
  have ha := secrecyDefect_approximation p hp h (fun z => Φ (x z)) (fun z => Φ (y z))
  apply ha.trans
  apply add_le_add le_rfl
  unfold blockNorm
  apply Finset.sum_le_sum
  intro z _
  change ‖Φ (x z) - Φ (y z)‖ ≤ ‖x z - y z‖
  rw [← map_sub]
  exact hΦ _

end CVQKD.Parallel.Extraction
