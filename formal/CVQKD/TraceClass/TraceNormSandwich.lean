import CVQKD.TraceClass.TraceNormCharacterization

/-! Algebra and square-root-column trace expansion for retained-register
measurement sandwiches in the actual Hermitian trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {H G L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem sandwichMap_comp (A : G →L[ℂ] L) (B : H →L[ℂ] G) (T : HermitianTC H) :
    sandwichMap A (sandwichMap B T) = sandwichMap (A ∘L B) T := by
  apply operator_injective
  simp only [sandwichMap_operator, sandwich, adjoint_comp, comp_assoc]

/-- The positive output trace is the sum of energies of the literal square-root
columns after applying the retained-register map. -/
theorem positive_hasSum_sandwich_trace {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : HermitianTC H} (hT : Positive T) (A : H →L[ℂ] G) :
    HasSum (fun i => ‖A (CFC.sqrt (operator T) (b i))‖ ^ 2)
      (realTrace (sandwichMap A T)) := by
  have h := (traceCLM (H := G)).continuous.continuousAt.tendsto.comp
    ((sandwichCLM A).continuous.continuousAt.tendsto.comp (columnApprox_tendsto b hT))
  simpa only [Function.comp_def, columnApprox, map_sum, sandwichCLM, LinearMap.mkContinuous_apply,
    sandwichMap_rankOneHermitian, traceCLM, rankOneHermitian_trace,
    HasSum, SummationFilter.unconditional] using h

end CVQKD.TraceClass.HermitianTC
