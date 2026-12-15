import CVQKD.Discrete.Recovery.Integrated

/-! Specialization to the physical recovery after trace-preserving photon
compression. The channel is fixed by the supported input, while the
comparison vector can be any vector of the full two-copy space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution

variable {n m l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- Actual flagged comparison, with no cutoff or symmetry premise on ψ. -/
theorem recovered_two_mode (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s)
    (hh : 0 < T.h) (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m)
    (hL : T.DiskBound s L) (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (ψ : Joint n (CanonicalCopy n)) :
    Integrable (retainedDensity T L (recoveryChannel n K ρ e₀)
      (fixedEnsemble n K).unitary ψ) ∧
    retainedMass T L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary ψ ≤
      Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ :=
  integrated_two_mode T hs hh ha L hL (recoveryChannel n K ρ e₀)
    (recoveryChannel_positive ρ hρ hk e₀ he₀) (recoveryChannel_trace ρ hρ hk e₀ he₀)
    (fixedEnsemble n K).unitary ψ

/-- Subnormalized Eve state at the original discrete/continuous record. -/
def sampleState (L : Levels m →L[ℂ] Levels m) (ρ : TC (Joint n E)) (r : Fin n → Fin m)
    (y : Outcome n) : TC E :=
  crossMap (eveBra (recordSample L r y)) (eveBra (recordSample L r y)) ρ

theorem canonical_sample_sum (L : Levels m →L[ℂ] Levels m) (ρ : TC (Joint n E))
    (hρ : ρ.val.IsPositive) (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (e₀ : E) (he₀ : ‖e₀‖ = 1) (r : Fin n → Fin m) (y : Outcome n) :
    ∑ j, branchState (recoveryChannel n K ρ e₀) j
      (sampleVector L ((fixedEnsemble n K).unitary j) (canonicalInput n K ρ) r y) =
      sampleState L ρ r y := by
  unfold sampleVector
  simp_rw [canonical_branch ρ hρ hk e₀ he₀]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, (fixedEnsemble n K).weight_sum,
    Complex.ofReal_one, one_smul]
  rfl

/-- Keep Eve's complete output at every accepted record, before taking traces. -/
theorem canonical_accepted_sum (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (r : Fin n → Fin m) (y : Outcome n) :
    (∑ j, (T.accepted r).indicator (fun z => branchState (recoveryChannel n K ρ e₀) j
      (sampleVector L ((fixedEnsemble n K).unitary j) (canonicalInput n K ρ) r z)) y) =
      (T.accepted r).indicator (sampleState L ρ r) y := by
  by_cases hy : y ∈ T.accepted r
  · simp only [Set.indicator_of_mem hy]
    exact canonical_sample_sum L ρ hρ hk e₀ he₀ r y
  · simp only [Set.indicator_of_notMem hy, Finset.sum_const_zero]

def sampleDensity (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (ρ : TC (Joint n E)) (y : Outcome n) : ℝ :=
  ∑ r, (T.accepted r).indicator (fun z => (trace (sampleState L ρ r z)).re) y

theorem canonical_density (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1) :
    retainedDensity T L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
      (canonicalInput n K ρ) = sampleDensity T L ρ := by
  funext y
  unfold retainedDensity sampleDensity
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hy : y ∈ T.accepted r
  · simp only [Set.indicator_of_mem hy]
    rw [← Complex.re_sum, ← map_sum, canonical_sample_sum L ρ hρ hk e₀ he₀ r y]
  · simp only [Set.indicator_of_notMem hy, Finset.sum_const_zero]

/-- Comparison for the unrotated original record, including the same private
test and arbitrary additional measurable acceptance constraints. -/
theorem canonical_two_mode (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s)
    (hh : 0 < T.h) (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m)
    (hL : T.DiskBound s L) (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1) :
    Integrable (sampleDensity T L ρ) ∧
    (Real.pi⁻¹) ^ n * (∫ y, sampleDensity T L ρ y) ≤
      Real.exp (T.exponent s) * twoModeForm s T.h T.a (canonicalInput n K ρ) := by
  have hb := recovered_two_mode T hs hh ha L hL ρ hρ hk e₀ he₀ (canonicalInput n K ρ)
  rw [retainedMass, canonical_density T L ρ hρ hk e₀ he₀] at hb
  exact hb

end CVQKD.Discrete
