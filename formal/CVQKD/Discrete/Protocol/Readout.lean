import CVQKD.Discrete.Protocol.Attenuation
import CVQKD.Discrete.Protocol.Boundary
import CVQKD.Energy.AcceptedTruncation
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

/-- Bob volume divided by π^n, times counting measure on Alice's actual word. -/
abbrev Sample (n m : ℕ) := Outcome n × Words n m

def sampleMeasure (n m : ℕ) : Measure (Sample n m) :=
  ENNReal.ofReal ((Real.pi⁻¹)^n) • (volume.prod Measure.count)

def readout (z : Sample n m) : Joint n E →L[ℂ] E :=
  if z.1 ∈ T.accepted z.2 then eveBra (recordSample L z.2 z.1) else 0

def readDensity (z : Sample n m) : HermitianTC (Joint n E) →ₗ[ℝ] HermitianTC E :=
  sandwichMap (readout T L z)

theorem read_positive (z : Sample n m) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ) :
    Positive (readDensity T L z ρ) := sandwichMap_positive _ hp

theorem measurable_read_norm (ψ : Joint n E) :
    Measurable (fun z => ENNReal.ofReal (‖readout T L z ψ‖ ^ 2)) := by
  apply measurable_from_prod_countable_left
  intro r
  have hc : Continuous (fun y => eveBra (recordSample L r y) ψ) :=
    (continuous_eveBra.comp (continuous_recordSample L r)).clm_apply continuous_const
  convert ((hc.norm.pow 2).measurable.ennreal_ofReal.indicator (T.measurable_accepted r)) using 1
  funext y
  by_cases h : y ∈ T.accepted r <;> simp [readout,h]

theorem unrotated_action (x : Space (ABModes n)) : abAction n 1 x = x := by
  change secondQuantization (abUnitary n 1) x = _
  rw [show abUnitary n 1 = 1 from (abRepresentation n).map_one,secondQuantization_one]
  rfl

theorem readout_form {s : ℝ} (hs : 0 ≤ s) (ha : T.a^2 ≤ T.h)
    (hL : T.DiskBound s L) (ψ : Joint n E) :
    (∫⁻ z, ENNReal.ofReal (‖readout T L z ψ‖^2) ∂sampleMeasure n m) ≤
      ENNReal.ofReal (Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ) := by
  have he (y : Outcome n) : (∑ r : Words n m, ENNReal.ofReal (‖readout T L (y,r) ψ‖^2)) =
      branchDensity T L 1 ψ (ContinuousLinearMap.id ℂ E) y := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : y ∈ T.accepted r <;>
      simp [readout,h,sampleVector,unrotated_action,mass]
  have hi := closed_integrated_branch T hs ha L hL 1 ψ (ContinuousLinearMap.id ℂ E)
  rw [upperDensity_integral hs ha] at hi
  rw [sampleMeasure,lintegral_smul_measure,smul_eq_mul,
    lintegral_prod _ (measurable_read_norm T L ψ).aemeasurable]
  simp_rw [lintegral_count,tsum_fintype,he]
  refine (mul_le_mul_right hi _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
  unfold twoModeForm
  rw [two_mul,pow_add]
  congr 1
  ring

def cutoffCharge (n K : ℕ) (s P : ℝ) : ℝ :=
  Real.exp P * ((1+s)^(2*n+K+1))⁻¹

theorem readout_tail {s : ℝ} (hs : 0 ≤ s) (hh : T.h = 1) (ha : T.a = 0)
    (hL : T.DiskBound s L) (K : ℕ) (ψ : Joint n E) :
    (∫⁻ z, ENNReal.ofReal
      (‖readout T L z ((1 - evePhotonCutoff K : Joint n E →L[ℂ] Joint n E) ψ)‖^2)
      ∂sampleMeasure n m) ≤ ENNReal.ofReal (cutoffCharge n K s (T.exponent s) * ‖ψ‖^2) := by
  refine (readout_form T L hs (by rw [hh,ha]; norm_num) hL _).trans ?_
  rw [hh,ha,cutoffCharge,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (high_energy_form hs K ψ)
    (Real.exp_pos _).le)

end CVQKD.Discrete
