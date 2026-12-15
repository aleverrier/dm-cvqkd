import CVQKD.Discrete.Radial.Norms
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

/-- The same bounded operator on each coordinate of a Hilbert direct sum. -/
def fiberMap (I : Type*) (B : G →L[ℂ] H) : EveSpace I G →L[ℂ] EveSpace I H :=
  lp.mapCLM 2 (fun _ => B) (norm_nonneg B) (fun _ => le_rfl)

omit [CompleteSpace G] [CompleteSpace H] in
theorem fiberMap_apply (B : G →L[ℂ] H) (x : EveSpace I G) (i : I) :
    fiberMap I B x i = B (x i) := rfl

theorem fiber_adjoint (I : Type*) (B : G →L[ℂ] H) :
    adjoint (fiberMap I B) = fiberMap I (adjoint B) := by
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left, lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun i => (adjoint_inner_left B _ _).symm

theorem fiber_isometry (I : Type*) (S : H →L[ℂ] H)
    (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H) :
    adjoint (fiberMap I S) ∘L fiberMap I S = ContinuousLinearMap.id ℂ _ := by
  ext x : 1
  rw [fiber_adjoint]
  apply lp.ext
  funext i
  exact unraise S hs (x i)

omit [CompleteSpace H] in
theorem fiber_power (B : H →L[ℂ] H) (a : ℕ) (x : EveSpace I H) (i : I) :
    ((fiberMap I B)^a) x i = (B^a) (x i) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ',pow_succ' B,radial_product,radial_product,fiberMap_apply,ih]

theorem fiber_unit (S : H →L[ℂ] H) (a m : ℕ) :
    matrixUnit (fiberMap I S) a m = fiberMap I (matrixUnit S a m) := by
  ext x : 1
  apply lp.ext
  funext i
  rw [matrixUnit,comp_apply,fiber_power,peel_apply,lp.coeFn_sub,Pi.sub_apply,
    fiber_adjoint,fiber_power,fiberMap_apply,fiber_power,fiberMap_apply,
    matrixUnit,comp_apply,peel_apply]

end CVQKD.Discrete
