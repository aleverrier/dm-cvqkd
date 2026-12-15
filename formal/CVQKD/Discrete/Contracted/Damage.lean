import CVQKD.Discrete.Contracted.Wave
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

theorem contracted_error (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
    (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Set ParameterMatrix) {Λ : ParameterMatrix} (hb : ‖B Λ‖ ≤ 1)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {δ : ℝ} (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2)
    (hf : Λ ∈ G → filterCost hn hΛ hR (chosenBasis (Space (Fin n))) ≤ ENNReal.ofReal δ) :
    (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j
      (rotatedRow L (U j) (G.indicator (contractWave B (originalWave n)) Λ -
        G.indicator (contractWave B (filteredWave n R)) Λ) r y))) ≤
          ENNReal.ofReal (Real.pi^n * (frameConstant n L * δ)) := by
  by_cases h : Λ ∈ G
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,← mul_assoc]
    let d := chosenBasis (Space (Fin n))
    let A := contractWave B (originalWave n) Λ - contractWave B (filteredWave n R) Λ
    refine (integrated_frame d L U A W hw).trans ?_
    have he (y : Outcome n) (x : Space (Fin n)) :
        mass (A y x) ≤ mass (waveError n R Λ y x) := by
      have hh : A y x = B Λ (waveError n R Λ y x) := by
        simp only [A,waveError,Pi.sub_apply,sub_apply,contractWave,comp_apply,map_sub]
      rw [hh]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (((B Λ).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)) 2)
    refine (mul_le_mul' le_rfl (lintegral_mono (fun y =>
      ENNReal.tsum_le_tsum (fun i => he y (d i))))).trans ?_
    rw [wave_mass hΛ hn hR d,frameConstant, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_assoc,mul_left_comm]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hf h))
  · simp [h,rotatedRow,mass]

end CVQKD.Discrete
