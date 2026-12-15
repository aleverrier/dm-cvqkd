import CVQKD.Discrete.Synthesis.Endpoint
import CVQKD.Discrete.Assembly.Mixture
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

def contractWave (B : X → CanonicalCopy n →L[ℂ] CanonicalCopy n) (F : X → Wave n) :
    X → Wave n := fun x y => B x ∘L F x y

omit [MeasurableSpace X] in
theorem contractRow (B : X → CanonicalCopy n →L[ℂ] CanonicalCopy n) (F : X → Wave n)
    (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n) (r : Words n m) (y : Outcome n)
    (x : X) : rotatedRow L U (contractWave B F x) r y = B x (rotatedRow L U (F x) r y) := rfl

theorem bounded_contracted [SFinite μ] (L : Levels m →L[ℂ] Levels m)
    {B : X → CanonicalCopy n →L[ℂ] CanonicalCopy n} (hb : AEStronglyMeasurable B μ)
    (hc : ∀ x, ‖B x‖ ≤ 1) {F : X → Wave n} (hf : boundedRows μ L F) :
    boundedRows μ L (contractWave B F) := by
  obtain ⟨hm,c,he⟩ := hf
  constructor
  · have hh : Continuous (fun p : (CanonicalCopy n →L[ℂ] CanonicalCopy n) ×
        (Space (Fin n) →L[ℂ] CanonicalCopy n) => p.1 ∘L p.2) := by fun_prop
    exact hh.comp_aestronglyMeasurable (hb.comp_fst.prodMk hm)
  · refine ⟨c,?_⟩
    filter_upwards [he] with x hx
    intro U r y
    rw [contractRow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (((B x).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hc x))) 2).trans (hx U r y)

variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

theorem RadialExpansion.normalized_operator (h : RadialExpansion n η g ψ) :
    AEStronglyMeasurable (radialOperator n g) (normalizedMeasure n η) :=
  h.operator.smul_measure (_ : ℝ≥0∞)

end CVQKD.Discrete
