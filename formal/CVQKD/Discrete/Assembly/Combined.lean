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

variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)

def assembled (μ : Measure X) (b : X → ℂ) (F : X → Wave n) (z : Sample n m) (j : J) :=
  ∫ x, b x • testedRow T L (U j) F z.2 z.1 x ∂μ

omit [Fintype J] in
theorem assembled_meas [SFinite μ] {b : X → ℂ} {F : X → Wave n}
    (hb : AEStronglyMeasurable b μ) (hf : Wave.Meas μ F) (j : J) :
    AEStronglyMeasurable (fun z => assembled T L U μ b F z j) (sampleMeasure n m) := by
  let f (r : Words n m) (y : Outcome n) := assembled T L U μ b F (y,r) j
  have hm (r : Words n m) : AEStronglyMeasurable (f r) volume :=
    (hb.comp_fst.smul (tested_meas T L hf (U j) r)).prod_swap.integral_prod_right'
  have he : (fun z => assembled T L U μ b F z j) =
      fun z : Sample n m => ∑ r, {z : Sample n m | z.2 = r}.indicator (fun z => f r z.1) z := by
    funext z
    simp [Set.indicator,f]
  rw [he,sample_word_product]
  let _ : SFinite (wordMeasure n m) := by unfold wordMeasure; infer_instance
  exact Finset.aestronglyMeasurable_fun_sum _ fun r _ =>
    (hm r).comp_fst.indicator (measurable_snd (measurableSet_singleton r))

theorem Instrument.emit_meas (D : Instrument H J E) {v : X → J → H}
    (hv : ∀ j, AEStronglyMeasurable (fun x => v x j) μ) :
    AEStronglyMeasurable (fun x => D.emit (v x)) μ := by
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  exact ((diagonalBlock j).continuous.comp
    (D.apply.continuous.comp continuous_rankOneHermitian)).comp_aestronglyMeasurable (hv j)

omit [Fintype J] in
theorem assembled_difference [IsFiniteMeasure μ] {b : X → ℂ}
    {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G)
    (j : J) (r : Words n m) : ∀ᵐ y ∂volume,
      assembled T L U μ b F (y,r) j - assembled T L U μ b G (y,r) j =
        ∫ x, b x • testedRow T L (U j) (fun x => F x - G x) r y x ∂μ := by
  filter_upwards [tested_square T L hf (U j) r,tested_square T L hg (U j) r] with y h1 h2
  rw [assembled,assembled,← integral_sub (coherent_smul hb h1).1 (coherent_smul hb h2).1]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hy : y ∈ T.accepted r <;> simp [testedRow,rotatedRow,hy,smul_sub]

end CVQKD.Discrete
