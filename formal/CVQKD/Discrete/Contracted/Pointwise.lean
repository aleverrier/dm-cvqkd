import CVQKD.Discrete.Contracted.Wave
import CVQKD.Discrete.Contracted.Reference
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

def contractedState (D : Instrument (CanonicalCopy n) J E)
    (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n) (Λ : ParameterMatrix) :=
  D.reference (completeReference (B Λ) (eveMarginal n Λ))

theorem pointwise_contracted (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)
    (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Set ParameterMatrix) (y : Outcome n)
    {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n) (hb : ‖B Λ‖ ≤ 1)
    {R : ℝ} (hR : 0 < R) :
    operator (∑ r, D.emit (fun j =>
      testedRow T L (U j) (G.indicator (contractWave B (filteredWave n R))) r y Λ)) ≤
      operator (prefactor n L R • (gaussianDensity n (bobVariance Λ) y • contractedState D B Λ)) := by
  have hp := eveMarginal_positive n hn Λ hΛ
  have ht := eveMarginal_trace n hn Λ hΛ
  by_cases hg : Λ ∈ G
  · let w := fun j r => B Λ (filteredSample hΛ hn hR L U y j r)
    have hh (r : Words n m) : D.emit (fun j =>
        testedRow T L (U j) (G.indicator (contractWave B (filteredWave n R))) r y Λ) =
        ‖bobFactor Λ y‖^2 •
          (if y ∈ T.accepted r then D.emit (fun j => w j r) else 0) := by
      by_cases h : y ∈ T.accepted r
      · simp only [testedRow,if_pos h,Set.indicator_of_mem hg,contractRow,map_smul,filtered_row hΛ hn hR L U,
          Instrument.emit_scale,w]
      · simp only [testedRow,if_neg h,D.emit_zero,smul_zero]
    simp_rw [hh]
    rw [← Finset.smul_sum,map_smul,map_smul,map_smul]
    refine le_trans (smul_le_smul_of_nonneg_left (D.word_bound w _ (completeReference (B Λ)
      (eveMarginal n Λ)) ((‖L‖^2)^n * (R/4)) (fun j =>
        sandwich_words (B Λ) hb hp ht (by positivity) _
          (filtered_frame hΛ hn hR L (secondQuantizationEquiv (U j)) (outcomeAction n (U j) y))))
      (sq_nonneg _)) ?_
    rw [smul_smul,smul_smul,bobFactor_norm hΛ]
    unfold prefactor contractedState filterConstant frameConstant
    exact le_of_eq (by rw [mul_right_comm])
  · have hh (r : Words n m) (j : J) :
        testedRow T L (U j) (G.indicator (contractWave B (filteredWave n R))) r y Λ = 0 := by
      simp [testedRow,rotatedRow,hg]
    simp only [hh,D.emit_zero,Finset.sum_const_zero,map_zero]
    rw [nonneg_iff_isPositive]
    exact ((D.reference_positive (completeReference_facts _ hb _ hp ht).1).smul
      (gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)).smul
        (prefactor_nonnegative L hR)

end CVQKD.Discrete
