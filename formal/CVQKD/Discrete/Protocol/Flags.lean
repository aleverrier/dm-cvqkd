import CVQKD.Discrete.Protocol.Exclusion
import CVQKD.Discrete.Protocol.Cutoff
import CVQKD.VirtualSymmetry.CanonicalComparisonBase
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels
  CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]

structure Instrument (H J E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype J] where
  map : TC H →ₗ[ℂ] TC (Blocks J E)
  pos : ∀ X, X.val.IsPositive → (map X).val.IsPositive
  tr : ∀ X, trace (map X) = trace X

variable (D : Instrument H J E) (U : J → ModeUnitary n)

def Instrument.apply : HermitianTC H →L[ℝ] HermitianTC (Blocks J E) :=
  positiveMapCLM (liftPositive D.map D.pos) (fun _ h => liftPositive_positive D.map D.pos h)
    zero_le_one (fun X _ => by
      change (trace (toTC (liftPositive D.map D.pos X))).re ≤ 1 * (trace (toTC X)).re
      rw [liftPositive_toTC,D.tr,one_mul])

theorem Instrument.apply_positive {X : HermitianTC H} (hx : Positive X) :
    Positive (D.apply X) := liftPositive_positive D.map D.pos hx

def postMap (z : Sample n m) : HermitianTC (Joint n H) →ₗ[ℝ] HermitianTC E :=
  if z.1 ∈ T.accepted z.2 then
    ∑ j, ((diagonalBlock j).comp D.apply).toLinearMap.comp
      (sandwichMap (eveBra (abAction n (U j) (recordSample L z.2 z.1))))
  else 0

def outputField (ψ : Joint n H) (z : Sample n m) : HermitianTC E :=
  postMap T L D U z (rankOneHermitian ψ)

omit [CompleteSpace E] in
theorem positive_finite_sum (g : J → HermitianTC E) (hg : ∀ j, Positive (g j)) :
    Positive (∑ j, g j) := by
  unfold Positive
  rw [map_sum]
  exact ContinuousLinearMap.isPositive_sum Finset.univ (fun j _ => hg j)

theorem postMap_positive (z : Sample n m) (ρ : HermitianTC (Joint n H)) (hp : Positive ρ) :
    Positive (postMap T L D U z ρ) := by
  by_cases hz : z.1 ∈ T.accepted z.2
  · rw [postMap,if_pos hz,LinearMap.sum_apply]
    apply positive_finite_sum
    intro j
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    apply diagonalBlock_positive
    apply D.apply_positive
    exact sandwichMap_positive _ hp
  · rw [postMap, if_neg hz,LinearMap.zero_apply]
    exact positive_zero

theorem output_pos (ψ : Joint n H) (z : Sample n m) : Positive (outputField T L D U ψ z) :=
  postMap_positive T L D U z _ (rankOneHermitian_positive ψ)

theorem output_eq (ψ : Joint n H) (r : Words n m) (y : Outcome n) :
    outputField T L D U ψ (y,r) = (T.accepted r).indicator
      (fun y => ∑ j, diagonalBlock j (D.apply (rankOneHermitian
        (sampleVector L (U j) ψ r y)))) y := by
  by_cases hz : y ∈ T.accepted r
  · simp only [outputField,postMap, hz,if_true,LinearMap.sum_apply,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, sandwichMap_rankOneHermitian,
      Set.indicator_of_mem hz,sampleVector]
  · simp [outputField,postMap,hz]

theorem measurable_output (ψ : Joint n H) : StronglyMeasurable (outputField T L D U ψ) := by
  let f (r : Words n m) (y : Outcome n) := outputField T L D U ψ (y,r)
  have hm (r : Words n m) : StronglyMeasurable (f r) := by
    unfold f
    simp_rw [output_eq]
    exact (continuous_finsetSum _ (fun j _ => (diagonalBlock j).continuous.comp
      (D.apply.continuous.comp (continuous_rankOneHermitian.comp
        (continuous_sampleVector L (U j) ψ r))))).stronglyMeasurable.indicator
          (T.measurable_accepted r)
  have he : outputField T L D U ψ = fun z : Sample n m =>
      ∑ r, {z : Sample n m | z.2 = r}.indicator (fun z => f r z.1) z := by
    funext z
    simp [Set.indicator,f]
  rw [he]
  exact Finset.univ.stronglyMeasurable_fun_sum fun r _ =>
    ((hm r).comp_measurable measurable_fst).indicator
      (measurable_snd (measurableSet_singleton r))

theorem output_trace (ψ : Joint n H) (y : Outcome n) :
    ∑ r, realTrace (outputField T L D U ψ (y,r)) = retainedDensity T L D.map U ψ y := by
  rw [retainedDensity,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [output_eq]
  by_cases hz : y ∈ T.accepted r
  · simp only [Set.indicator_of_mem hz,map_sum]
    rfl
  · simp [hz]

end CVQKD.Discrete
