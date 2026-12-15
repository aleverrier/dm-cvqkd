import CVQKD.Discrete.Assembly.Record
import CVQKD.Discrete.Assembly.Pointwise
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

variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (U : J → ModeUnitary n)

theorem collected_error [IsProbabilityMeasure μ] {b : X → ℂ}
    {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G)
    {c t : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c)
    (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (hp : ∀ᵐ x ∂μ,
      (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j (rotatedRow L (U j) (F x - G x) r y))) ≤
        ENNReal.ofReal (Real.pi^n * t)) :
    (∫⁻ z, ∑ j, mass (W j
      (assembled T L U μ b F z j - assembled T L U μ b G z j)) ∂sampleMeasure n m) ≤
        ENNReal.ofReal (c*t) := by
  let p (j : J) (r : Words n m) (x : X) :=
    ∫⁻ y, mass (W j (testedRow T L (U j) (fun u => F u - G u) r y x))
  refine combined_mass (a := assembled T L U μ b F) (b := assembled T L U μ b G)
    (assembled_meas T L U hb.1 hf.1) (assembled_meas T L U hb.1 hg.1)
    W p (le_trans (integral_nonneg (fun _ => sq_nonneg _)) hc)
    (fun j r => row_error T L U hb hf hg hc (W j) j r) ?_
  filter_upwards [hp] with x hx
  refine le_trans ?_ hx
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro r _
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ T.accepted r
  · exact le_of_eq (by simp only [testedRow,if_pos hy])
  · simp [testedRow,hy,mass]

theorem tested_error (G : Set ParameterMatrix) {Λ : ParameterMatrix}
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {δ : ℝ} (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2)
    (hf : Λ ∈ G → filterCost hn hΛ hR (chosenBasis (Space (Fin n))) ≤ ENNReal.ofReal δ) :
    (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j
      (rotatedRow L (U j) (G.indicator (originalWave n) Λ -
        G.indicator (filteredWave n R) Λ) r y))) ≤
          ENNReal.ofReal (Real.pi^n * (frameConstant n L * δ)) := by
  by_cases h : Λ ∈ G
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,← mul_assoc]
    exact wave_integral hΛ hn hR _ L U W hw (hf h)
  · simp [h,rotatedRow,mass]

end CVQKD.Discrete
