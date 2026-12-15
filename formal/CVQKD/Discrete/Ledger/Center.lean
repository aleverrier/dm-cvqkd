import CVQKD.Discrete.Ledger.Heat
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

def entropyDifference (Λ : ParameterMatrix) :=
  thermalNats (unconditionalFirstRatio Λ) + thermalNats (unconditionalSecondRatio Λ) -
    thermalNats (conditionalRatio Λ)

def heatCorrection (Λ : ParameterMatrix) (x u v : ℝ) :=
  centeredHeat (unconditionalFirstRatio Λ) x + centeredHeat (unconditionalSecondRatio Λ) x +
    centeredHeat (conditionalRatio Λ) (-x) - Real.log (1+opticalSlope u x*coldDrop v x)

theorem interval_log {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {x u v : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 ≤ v) (hv' : v ≤ conditionalRatio Λ) :
    0 < intervalFactor Λ x u v ∧
    Real.log (intervalFactor Λ x u v) = x*entropyDifference Λ + heatCorrection Λ x u v := by
  obtain ⟨ha,ha'⟩ := thermal_log_split (unconditionalFirstRatio_nonneg Λ hΛ)
    (unconditionalFirstRatio_lt_one Λ hΛ) hx'
  obtain ⟨hb,hb'⟩ := thermal_log_split (unconditionalSecondRatio_nonneg Λ hΛ)
    (unconditionalSecondRatio_lt_one Λ hΛ) hx'
  obtain ⟨hc,hc'⟩ := thermal_log_split (conditionalRatio_nonneg Λ hΛ)
    (conditionalRatio_lt_one Λ hΛ) (show -x < 1 by linarith)
  rw [sub_neg_eq_add] at hc hc'
  have hs := slope_pos hx hx' hu hu'
  have hd := coldDrop_nonneg hv (hv'.trans_lt (conditionalRatio_lt_one Λ hΛ)) hx
  rw [intervalFactor,marginalPower,pow_one]
  refine ⟨by positivity,?_⟩
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) hc.ne',
    Real.log_mul ha.ne' hb.ne',ha',hb',hc',entropyDifference,heatCorrection]
  ring

def centeredRate (n : ℕ) (b : ℝ) (Λ : ParameterMatrix) (x u v : ℝ) :=
  entropyDifference Λ / Real.log 2 +
    ((125+b)/n + heatCorrection Λ x u v)/(x*Real.log 2)

theorem fixedTilt_of_centered {η b w x : ℝ} {G : Set ParameterMatrix} (hn : 0 < n)
    (hη : η < 1) (hx : 0 < x) (hx' : x < 1)
    (h : ∀ Λ ∈ truncatedDomain η, Λ ∈ G → ∃ u v : ℝ, 0 < u ∧ u < 1 ∧
      unconditionalFirstRatio Λ ≤ u ∧ unconditionalSecondRatio Λ ≤ u ∧
      0 ≤ v ∧ v ≤ conditionalRatio Λ ∧ centeredRate n b Λ x u v ≤ w/n) :
    FixedTilt n η b w x G := by
  intro Λ hΛ hG
  obtain ⟨u,v,hu,hu',ha,hb,hv,hv',he⟩ := h Λ hΛ hG
  obtain ⟨hp,hl⟩ := interval_log (truncatedDomain_subset_matrixBall hη hΛ) hx hx' hu hu' hv hv'
  refine ⟨u,v,hu,hu',ha,hb,hv,hv',?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_rpow (by norm_num),Real.log_pow,hl,Real.log_exp]
  unfold centeredRate at he
  field_simp at he
  linarith only [he]

end CVQKD.Discrete
