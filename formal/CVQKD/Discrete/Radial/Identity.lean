import CVQKD.Discrete.Radial.Duplicates
import CVQKD.Discrete.Radial.Matrix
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

theorem duplicate_mass (hn : 0 < n) (K m : ℕ) (v : PhysicalSpace n) :
    (∑ a : Fin (K+1), ‖duplicate n m a v‖^2) ≤ ‖v‖^2 := by
  have he := unit_total _ (fiber_isometry (Occupation (ABModes n)) _ (pairShift_isometry hn))
    (K+1) m (physicalEveEquiv n v)
  simp only [fiber_unit,LinearIsometryEquiv.norm_map] at he
  simp only [duplicate,LinearIsometryEquiv.norm_map,copyUnit]
  exact he

theorem duplicate_recover (hn : 0 < n) {K : ℕ} (v : PhysicalSpace n)
    (hw : copyPhotonCutoff n K v = v) (m : ℕ) :
    (∑ a : Fin (K+1), copyUnit n a m (physicalEveEquiv n (duplicate n m a v))) =
      physicalEveEquiv n v := by
  let S := fiberMap (Occupation (ABModes n)) (pairShift n)
  have hs := fiber_isometry (Occupation (ABModes n)) _ (pairShift_isometry hn)
  have hz : ((adjoint S)^(K+1)) (physicalEveEquiv n v) = 0 := by
    apply lp.ext
    funext d
    unfold S
    rw [fiber_adjoint, fiber_power,
      shift_nilpotent hn K _ (fiber_supported v hw d)]
    rfl
  have he := radial_sum S (K+1) (physicalEveEquiv n v) hz
  simp only [duplicate_map,copyUnit,← fiber_unit, matrixUnit_back _ hs]
  exact he

end CVQKD.Discrete
