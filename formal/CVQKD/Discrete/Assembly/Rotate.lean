import CVQKD.Discrete.Assembly.Mass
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

def rotatedRow (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (A : Outcome n → Space (Fin n) →L[ℂ] H) (r : Words n m) (y : Outcome n) :=
  A (outcomeAction n U y) (star (secondQuantizationEquiv U (aliceSample L r)))

/-- The different rotations disappear by a separate change of variables
in each flag, after which the trace effects sum to the identity. -/
theorem integrated_frame (d : HilbertBasis I ℂ (Space (Fin n))) (L : Levels m →L[ℂ] Levels m)
    (U : J → ModeUnitary n) (A : Outcome n → Space (Fin n) →L[ℂ] H)
    (W : J → H →L[ℂ] H) (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) :
    (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j (rotatedRow L (U j) A r y))) ≤
      ENNReal.ofReal ((‖L‖^2)^n) * ∫⁻ y, ∑' i, mass (A y (d i)) := by
  let f (j : J) (r : Words n m) (y : Outcome n) :=
    mass (W j (A y (star (secondQuantizationEquiv (U j) (aliceSample L r)))))
  have he (j : J) (r : Words n m) :
      (∫⁻ y, mass (W j (rotatedRow L (U j) A r y))) = ∫⁻ y, f j r y :=
    (outcomeAction_measurePreserving n (U j)).lintegral_comp_emb
      (outcomeAction n (U j)).toHomeomorph.measurableEmbedding (f j r)
  simp_rw [he]
  refine le_trans (Finset.sum_le_sum (fun j _ => sum_lower (f j))) ?_
  refine le_trans (sum_lower (fun j y => ∑ r, f j r y)) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  refine le_trans (Finset.sum_le_sum fun j _ =>
    frame_mass d L (secondQuantizationEquiv (U j)) ((W j).comp (A y))) ?_
  rw [← Finset.mul_sum]
  exact le_of_eq (congrArg (ENNReal.ofReal ((‖L‖^2)^n) * ·)
    (split_mass (fun i => A y (d i)) W hw))

end CVQKD.Discrete
