import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
open scoped Matrix.Norms.L2Operator
open Set TopologicalSpace MeasureTheory
namespace CVQKD.Purification
variable (I : Type*) [Fintype I] [DecidableEq I]

instance unitaryGroup_compactSpace : CompactSpace (Matrix.unitaryGroup I ℂ) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact (unitary (Matrix I I ℂ) : Set (Matrix I I ℂ))
  apply (isCompact_closedBall (0 : Matrix I I ℂ) 1).of_isClosed_subset isClosed_unitary
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  nontriviality (Matrix I I ℂ)
  exact (CStarRing.norm_of_mem_unitary hU).le

instance unitaryGroup_measurableSpace : MeasurableSpace (Matrix.unitaryGroup I ℂ) :=
  borel _

instance unitaryGroup_borelSpace : BorelSpace (Matrix.unitaryGroup I ℂ) := ⟨rfl⟩

/-- Haar measure normalized on the entire compact unitary group. -/
def unitaryHaar : Measure (Matrix.unitaryGroup I ℂ) := Measure.haarMeasure ⊤

instance unitaryHaar_probability : IsProbabilityMeasure (unitaryHaar I) where
  measure_univ := by
    simpa only [unitaryHaar, ← PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (Matrix.unitaryGroup I ℂ))))

instance unitaryHaar_leftInvariant : (unitaryHaar I).IsMulLeftInvariant :=
  inferInstanceAs ((Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup I ℂ))).IsMulLeftInvariant)

end CVQKD.Purification
