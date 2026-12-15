import CVQKD.Discrete.Matching.Code
import CVQKD.Discrete.Matching.Envelope
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete


open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {V Tag : Type*} [Fintype V] [Fintype Tag] [DecidableEq Tag]
  (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

abbrev Public (n t : ℕ) (q : Quantization) (V Tag : Type*) :=
  Message n t q × V × Tag

def Code.checked := verified (D.kernel T) w hw tag

def rawFactor (n : ℕ) (w : V → ℝ) (v : V) := w v / (2 : ℝ)^(2*n)

theorem Code.checked_le (z : RawTargets n) (j : Public n t q V Tag) (x : Sample n m) :
    (correctR (D.checked T w hw tag)).weight (z,j) x ≤
      rawFactor n w j.2.1 * cellWeight D.blocks z j.1.1 x.1 := by
  have hp := hw.1 j.2.1
  have hc : 0 ≤ cellWeight D.blocks z j.1.1 x.1 := by
    unfold cellWeight
    split <;> simp
  have ha := mul_nonneg (show 0 ≤ rawFactor n w j.2.1 by unfold rawFactor; positivity) hc
  change D.weight T ((z,z),j.1) x * verifyWeight w tag z z j.2 ≤ _
  by_cases h : D.send z x.1 = j.1
  · have hs : announce n D.blocks q z x.1 = j.1.1 := congrArg Prod.fst h
    simp only [Code.weight,h,if_true,verifyWeight]
    split_ifs
    all_goals first | exact (by rw [zero_mul]; exact ha) | exact (by rw [mul_zero]; exact ha) |
      (simp only [rawFactor,cellWeight,hs,if_true]; ring_nf; exact le_rfl)
  · simpa only [Code.weight,h,if_false,zero_mul] using ha

theorem Code.cell_le {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x))
    (z : RawTargets n) (j : Public n t q V Tag) :
    operator ((correctR (D.checked T w hw tag)).mapDensity f (sampleMeasure n m) (z,j)) ≤
      rawFactor n w j.2.1 • operator (cellOutput D.blocks f z j.1.1) := by
  let K := correctR (D.checked T w hw tag)
  let a := rawFactor n w j.2.1
  let k := cellWeight D.blocks z j.1.1
  have ha : 0 ≤ a := div_nonneg (hw.1 _) (by positivity)
  have hk (y : Outcome n) : 0 ≤ k y := by unfold k cellWeight; split <;> simp
  have hu (y : Outcome n) : k y ≤ 1 := by unfold k cellWeight; split <;> simp
  have hi : Integrable (fun x : Sample n m => k x.1 • f x) (sampleMeasure n m) :=
    selectedDensity_integrable ((cell_measurable _ _ _).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall (fun x => hk x.1)) (Eventually.of_forall (fun x => hu x.1)) hf
  have hq := hp.mono fun x h => h.smul (hk x.1)
  unfold cellOutput
  rw [← map_smul, ← densityIntegral_smul hi hq ha]
  refine densityIntegral_operator_mono (K.integrable_weighted hf (z,j)) (hi.smul a)
    (selectedDensity_positive (Eventually.of_forall (K.nonneg (z,j))) hp)
    (hq.mono fun x h => h.smul ha) ?_
  filter_upwards [hp] with x hx
  simp only [selectedDensity,smul_smul,map_smul]
  exact smul_le_smul_of_nonneg_right (D.checked_le T w hw tag z j x)
    (by rw [nonneg_iff_isPositive]; exact hx)

end CVQKD.Discrete
