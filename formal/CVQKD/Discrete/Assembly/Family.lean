import CVQKD.Discrete.Assembly.WaveCost
import CVQKD.Discrete.Assembly.Measurable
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

open MeasureTheory.Measure

def testedRow (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (U : ModeUnitary n) (F : X → Wave n) (r : Words n m) (y : Outcome n) (x : X) :=
  if y ∈ T.accepted r then rotatedRow L U (F x) r y else 0

def boundedRows (μ : Measure X) (L : Levels m →L[ℂ] Levels m) (F : X → Wave n) :=
  Wave.Meas μ F ∧ ∃ c : ℝ, ∀ᵐ x ∂μ, ∀ (U : ModeUnitary n) (r : Words n m) (y : Outcome n),
    ‖rotatedRow L U (F x) r y‖^2 ≤ c

variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)

theorem tested_meas [SFinite μ] {F : X → Wave n} (hf : Wave.Meas μ F)
    (U : ModeUnitary n) (r : Words n m) :
    AEStronglyMeasurable (fun p : X × Outcome n => testedRow T L U F r p.2 p.1)
      (μ.prod volume) := by
  have hh := (Wave.row hf L U r).indicator (measurable_snd (T.measurable_accepted r))
  exact hh.congr (Eventually.of_forall fun p => by simp [Set.indicator,testedRow])

theorem tested_square [IsFiniteMeasure μ] {F : X → Wave n} (hf : boundedRows μ L F)
    (U : ModeUnitary n) (r : Words n m) :
    ∀ᵐ y ∂volume, MemLp (testedRow T L U F r y) 2 μ := by
  obtain ⟨hm,c,hc⟩ := hf
  filter_upwards [(tested_meas T L hm U r).prodMk_right] with y hy
  refine (memLp_two_iff_integrable_sq_norm hy).mpr ?_
  refine (integrable_const (|c|)).mono' (hy.norm.pow 2) ?_
  filter_upwards [hc] with x hx
  change ‖‖testedRow T L U F r y x‖^2‖ ≤ |c|
  rw [Real.norm_of_nonneg (sq_nonneg _),testedRow]
  split
  · exact (hx U r y).trans (le_abs_self c)
  · simp

theorem bounded_indicator {F : X → Wave n} (hf : boundedRows μ L F)
    {G : Set X} (hg : MeasurableSet G) : boundedRows μ L (G.indicator F) := by
  obtain ⟨hm,c,hc⟩ := hf
  refine ⟨?_,|c|,?_⟩
  · have hh := AEStronglyMeasurable.indicator hm
      (show MeasurableSet {p : X × Outcome n | p.1 ∈ G} from measurable_fst hg)
    exact hh.congr (Eventually.of_forall fun p => by
      by_cases h : p.1 ∈ G <;> simp [Set.indicator,h])
  · filter_upwards [hc] with x hx
    intro U r y
    by_cases h : x ∈ G
    · rw [Set.indicator_of_mem h]
      exact (hx U r y).trans (le_abs_self c)
    · rw [Set.indicator_of_notMem h]
      simp [rotatedRow]

variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem bounded_original :
    boundedRows (normalizedMeasure n η) L (originalWave n) :=
  ⟨original_meas hn h0 h1,frameConstant n L,(ae_parameter_posDef n h1).mono fun _ hΛ =>
    unfiltered_bound hΛ (by omega) L⟩

theorem bounded_protected {R : ℝ} (hR : 0 < R) :
    boundedRows (normalizedMeasure n η) L (filteredWave n R) :=
  ⟨protected_meas hn h0 h1 hR,filterConstant n L R,(ae_parameter_posDef n h1).mono fun _ hΛ =>
    protected_bound hΛ (by omega) hR L⟩

end CVQKD.Discrete
