import CVQKD.Discrete.Assembly.Family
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

def comparisonState (D : Instrument (CanonicalCopy n) J E) (Λ : ParameterMatrix) :=
  D.reference (eveMarginal n Λ)

def prefactor (n : ℕ) (L : Levels m →L[ℂ] Levels m) (R : ℝ) :=
  Real.pi^n * filterConstant n L R

theorem prefactor_nonnegative (L : Levels m →L[ℂ] Levels m) {R : ℝ} (hR : 0 < R) :
    0 ≤ prefactor n L R := by
  unfold prefactor filterConstant frameConstant
  positivity

theorem pointwise_protected (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)
    (G : Set ParameterMatrix) (y : Outcome n)
    {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
    {R : ℝ} (hR : 0 < R) :
    operator (∑ r, D.emit (fun j =>
      testedRow T L (U j) (G.indicator (filteredWave n R)) r y Λ)) ≤
      operator (prefactor n L R • (gaussianDensity n (bobVariance Λ) y • comparisonState D Λ)) := by
  by_cases hg : Λ ∈ G
  · let w := filteredSample hΛ hn hR L U y
    have hh (r : Words n m) : D.emit (fun j =>
        testedRow T L (U j) (G.indicator (filteredWave n R)) r y Λ) =
        ‖bobFactor Λ y‖^2 •
          (if y ∈ T.accepted r then D.emit (fun j => w j r) else 0) := by
      by_cases h : y ∈ T.accepted r
      · simp only [testedRow,if_pos h,Set.indicator_of_mem hg,filtered_row hΛ hn hR L U,
          Instrument.emit_scale,w]
      · simp only [testedRow,if_neg h,D.emit_zero,smul_zero]
    simp_rw [hh]
    rw [← Finset.smul_sum,map_smul,map_smul,map_smul]
    refine le_trans (smul_le_smul_of_nonneg_left (filtered_recovery hΛ hn hR T L D U y)
      (sq_nonneg _)) ?_
    rw [smul_smul,smul_smul,bobFactor_norm hΛ]
    unfold prefactor comparisonState filterConstant frameConstant
    exact le_of_eq (by rw [mul_right_comm])
  · have hh (r : Words n m) (j : J) :
        testedRow T L (U j) (G.indicator (filteredWave n R)) r y Λ = 0 := by
      simp [testedRow,rotatedRow,hg]
    simp only [hh,D.emit_zero,Finset.sum_const_zero,map_zero]
    rw [nonneg_iff_isPositive]
    exact ((D.reference_positive (eveMarginal_positive n hn Λ hΛ)).smul
      (gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)).smul
        (prefactor_nonnegative L hR)

end CVQKD.Discrete
