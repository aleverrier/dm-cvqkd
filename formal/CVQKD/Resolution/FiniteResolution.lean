import CVQKD.Resolution.Reproducing
import CVQKD.Resolution.Extraction
import CVQKD.Resolution.FiniteAssembly

/-! Exact finite-sector and finite projected resolutions on the reviewed physical
pair spans, for the manuscript's literal invariant measure. All analytic premises
of the intermediate extraction and assembly implications are discharged below. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
namespace CVQKD.Resolution
open CVQKD.Fock

/-- The reviewed finite-sector resolution, including actual scalar integrability. -/
theorem finiteSectorResolution (n : ℕ) (hn : 4 ≤ n) (k l : ℕ)
    (u v : PhysicalSpace n) (hu : u ∈ pairSector n k) (hv : v ∈ pairSector n l) :
    Integrable (sectorMatrixElement n k l u v) (manuscriptMeasure n) ∧
      (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) =
        if k = l then inner ℂ u v else 0 := by
  refine ⟨integrable_sectorMatrixElement hn k l u v, ?_⟩
  apply sectorIntegral_of_reproducing n hn _ k l u v hu hv
  intro k u _ A hA
  exact bounded_holomorphic_reproducing n hn
    (fun Z => inner ℂ u (coherentSector n k Z))
    (measurable_sectorAmplitude n k u)
    (differentiable_sectorAmplitude n k u).differentiableOn
    (sectorAmplitude_bounded n k u) A hA

/-- The reviewed finite projected resolution, with the exact literal cutoff vector. -/
theorem finiteProjectedResolution (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    (u v : PhysicalSpace n) (hu : u ∈ pairCutoff n K) (hv : v ∈ pairCutoff n K) :
    Integrable (fun A => inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v) (manuscriptMeasure n) ∧
    (∫ A, inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v ∂manuscriptMeasure n) = inner ℂ u v := by
  apply finiteProjectedResolution_of_sectorIntegral n hn _ K u v hu hv
  intro k l u v hu hv
  exact (finiteSectorResolution n hn k l u v hu hv).2

#print axioms finiteSectorResolution
#print axioms finiteProjectedResolution
end CVQKD.Resolution
