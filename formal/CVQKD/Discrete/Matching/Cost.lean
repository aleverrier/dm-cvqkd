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

/-- Comparison on the full honest record before any decoding or release
of the syndrome. The reference condition is checked on Bob's actual cells. -/
def cellCosts (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E) (A : ℝ) :
    Set ℝ :=
  {d | ∃ f : Sample n m → HermitianTC E, Integrable f (sampleMeasure n m) ∧
    (∀ᵐ x ∂sampleMeasure n m, Positive (f x)) ∧
    (∫ x, realTrace (f x) ∂sampleMeasure n m) ≤ 1 ∧ CellBound hn q f A ∧
    d = ∫ x, ‖g x - f x‖ ∂sampleMeasure n m}

def cellCost (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E) (A : ℝ) :=
  sInf (cellCosts hn q g A)

theorem cellCost_nonempty (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E)
    (A : ℝ) : (cellCosts hn q g A).Nonempty := by
  refine ⟨_,fun _ => 0,integrable_zero _ _ _,Eventually.of_forall (fun _ => positive_zero),
    by simp,⟨fun _ => 0,fun _ => positive_zero,by simp,?_⟩,rfl⟩
  intro z c
  simp [cellOutput]

theorem cellCost_witness (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E)
    {A : ℝ} {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x))
    (hm : (∫ x, realTrace (f x) ∂sampleMeasure n m) ≤ 1) (hc : CellBound hn q f A) :
    cellCost hn q g A ≤ ∫ x, ‖g x - f x‖ ∂sampleMeasure n m := by
  apply csInf_le _ (show _ ∈ cellCosts hn q g A from ⟨f,hf,hp,hm,hc,rfl⟩)
  refine ⟨0,?_⟩
  rintro d ⟨_,_,_,_,_,rfl⟩
  exact integral_nonneg (fun _ => norm_nonneg _)

end CVQKD.Discrete
