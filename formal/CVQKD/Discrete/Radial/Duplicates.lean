import CVQKD.Discrete.Radial.Support
import CVQKD.Discrete.Radial.Lift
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

def copyUnit (n a m : ℕ) := fiberMap (Occupation (ABModes n)) (matrixUnit (pairShift n) a m)
def duplicate (n m a : ℕ) (v : PhysicalSpace n) :=
  (physicalEveEquiv n).symm (copyUnit n m a (physicalEveEquiv n v))

theorem duplicate_map (m a : ℕ) (v : PhysicalSpace n) :
    physicalEveEquiv n (duplicate n m a v) = copyUnit n m a (physicalEveEquiv n v) :=
  (physicalEveEquiv n).apply_symm_apply _

theorem fiber_supported {K : ℕ} (v : PhysicalSpace n) (hv : copyPhotonCutoff n K v = v)
    (d : Occupation (ABModes n)) :
    photons (ABModes n) (· ≤ K) (physicalEveEquiv n v d) = physicalEveEquiv n v d := by
  apply lp.ext
  funext e
  have he := congrArg (fun x : PhysicalSpace n => x (pairedOccupation n d e)) hv
  simp only [copyPhotonCutoff,occupationProjection_apply,pairedOccupation_copyDegree] at he
  rw [photons,occupationProjection_apply,physicalEveEquiv_apply]
  split_ifs at he ⊢ <;> first | rfl | assumption

theorem fiber_vanish {K : ℕ} (v : PhysicalSpace n) (hv : abPhotonCutoff n K v = v)
    (d : Occupation (ABModes n)) (hd : K < d.degree) :
    physicalEveEquiv n v d = 0 := by
  apply lp.ext
  funext e
  have he := congrArg (fun x : PhysicalSpace n => x (pairedOccupation n d e)) hv
  simp only [abPhotonCutoff,occupationProjection_apply,pairedOccupation_abDegree,
    if_neg hd.not_ge] at he
  rw [physicalEveEquiv_apply,← he]
  rfl

theorem duplicate_support (hn : 0 < n) {K L : ℕ} (v : PhysicalSpace n)
    (hv : abPhotonCutoff n K v = v) (hw : copyPhotonCutoff n K v = v)
    (a m : ℕ) (hL : K + m ≤ L) :
    physicalPhotonCutoff n (2*L) (duplicate n m a v) = duplicate n m a v := by
  apply lp.ext
  funext x
  rw [physicalPhotonCutoff,occupationProjection_apply]
  split_ifs with h
  · rfl
  obtain ⟨⟨d,e⟩,rfl⟩ := (pairedOccupationEquiv n).surjective x
  rw [pairedOccupationEquiv_apply,← ab_add_copy_degree,pairedOccupation_abDegree,
    pairedOccupation_copyDegree] at h
  rw [pairedOccupationEquiv_apply,← physicalEveEquiv_apply,duplicate_map,copyUnit,fiberMap_apply]
  by_cases hd : K < d.degree
  · rw [fiber_vanish v hv d hd,map_zero]
    rfl
  have he := congrArg (fun z : CanonicalCopy n => z e)
    (unit_support hn K a m _ (fiber_supported v hw d))
  simp only [photons,occupationProjection_apply,if_neg (by omega : ¬ e.degree ≤ K+2*m)] at he
  exact he

end CVQKD.Discrete
