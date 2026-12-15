import CVQKD.Discrete.Gaussian.Recovered
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

open CVQKD.Invariant
variable {n m : ℕ}

theorem tuple_total (v w : TupleSpace n)
    (h : ∀ x : Outcome n, inner ℂ (tupleCoherent (WithLp.ofLp x)) v =
      inner ℂ (tupleCoherent (WithLp.ofLp x)) w) : v = w := by
  let U := occupationReindex (outcomeOccupationCopies n)
  apply U.injective
  apply eq_of_optical_inner_eq
  intro x
  rw [← aliceTuple_coherent]
  exact ((U.inner_map_map _ v).trans (h x)).trans (U.inner_map_map _ w).symm

/-- Extending the simultaneous rotation identity in Alice's bra gives
the unfiltered field for any actual discrete row and every Bob record. -/
theorem rotated_sample (L : Levels m →L[ℂ] Levels m) (Λ : ParameterMatrix)
    (U : ModeUnitary n) (r : Words n m) (y : Outcome n) :
    sampleVector L U (componentVector n Λ) r y =
      eveBra (secondQuantizationEquiv U (aliceSample L r))
        (finiteCopyBobVector n Λ (outcomeAction n U y)) := by
  let F := (abAction n U).toLinearIsometry.toContinuousLinearMap.comp (packRows y)
  let G := (secondQuantizationEquiv U).toLinearIsometry.toContinuousLinearMap.comp (aliceTuple n)
  let p := componentVector n Λ
  let w := finiteCopyBobVector n Λ (outcomeAction n U y)
  apply ext_inner_left ℂ
  intro u
  have he : adjoint F (eveCoordinate u p) = adjoint G (eveCoordinate u w) := by
    apply tuple_total
    intro x
    rw [adjoint_inner_right,adjoint_inner_right,← inner_eveBra,← inner_eveBra]
    change inner ℂ u (eveBra (abAction n U (packRows y (tupleCoherent (WithLp.ofLp x)))) p) =
      inner ℂ u (eveBra (secondQuantization U
        (aliceTuple n (tupleCoherent (WithLp.ofLp x)))) w)
    rw [packRows_coherent,abAction_opticalCoherent,aliceTuple_coherent,
      secondQuantization_opticalCoherent]
    exact congrArg (fun z => inner ℂ u z)
      (finiteCopyBobVector_aliceBra n Λ (outcomeAction n U x) (outcomeAction n U y)).symm
  change inner ℂ u (eveBra (F (tupleSample L r)) p) =
    inner ℂ u (eveBra (G (tupleSample L r)) w)
  rw [inner_eveBra,inner_eveBra,← adjoint_inner_right F,← adjoint_inner_right G,he]

/-- The factor removed for normalization is the true Bob density with
the π convention restored. It is independent of the recovery flag. -/
theorem normalized_sample (L : Levels m →L[ℂ] Levels m) (Λ : ParameterMatrix)
    (U : ModeUnitary n) (r : Words n m) (y : Outcome n) :
    bobAmplitude n Λ (outcomeAction n U y) (star (secondQuantizationEquiv U (aliceSample L r))) =
      ((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ) •
        sampleVector L U (componentVector n Λ) r y := by
  rw [bobAmplitude,amplitude_star,normalizedFiniteCopyBobVector,map_smul,rotated_sample]
  simp only [gaussianDensity,(outcomeAction n U).norm_map]

end CVQKD.Discrete
