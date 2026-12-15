import CVQKD.Discrete.Ledger.Logarithm
import CVQKD.Discrete.Ledger.Distance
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

/-- A fixed real tilt and a uniform bound on the same retained domain
as in the smaller-cutoff calculation. The distribution and the box
covering must be established separately for a numerical instance. -/
def FixedTilt (n : ℕ) (η b w x : ℝ) (G : Set ParameterMatrix) : Prop :=
  ∀ Λ ∈ truncatedDomain η, Λ ∈ G → ∃ u v : ℝ, 0 < u ∧ u < 1 ∧
    unconditionalFirstRatio Λ ≤ u ∧ unconditionalSecondRatio Λ ≤ u ∧
    0 ≤ v ∧ v ≤ conditionalRatio Λ ∧
    (((2:ℝ)^w)^(-x)) * (intervalFactor Λ x u v)^n ≤ Real.exp (-(125+b))

theorem FixedTilt.revised {η b w x : ℝ} {G : Set ParameterMatrix}
    (h : FixedTilt n η b w x G) (hx : 0 < x) (hx' : x < 1) :
    IntervalTest n η (revisedThreshold w x) (revisedTail b) G := by
  intro Λ hΛ hG
  obtain ⟨u,v,hu,hu',ha,hb,hv,hv',he⟩ := h Λ hΛ hG
  refine ⟨x,u,v,hx,hx',hu,hu',ha,hb,hv,hv',?_⟩
  have hr : (revisedThreshold w x)^(-x) = 2^19 * (((2:ℝ)^w)^(-x)) := by
    rw [revisedThreshold,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      show (w-19/x)*(-x) = 19 + w*(-x) by field_simp; ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem benchmark_length {K : ℕ} {η b c : ℝ} (w x : ℝ)
    (hK : 123163948 ≤ K) (hK' : K ≤ 123182827)
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) (hc : 0 ≤ c)
    (h : b ≤ c * 0.6931471803) {L : Levels m →L[ℂ] Levels m}
    (hL : frameConstant 100000000 L ≤ Real.exp b) (hL' : L ≠ 0)
    {ell : ℕ} (hlen : (ell:ℝ) ≤ 200000000 - (85 + (c + (w - 19 / x - 2))) -
      151906194 - 36 - 2 * 41) :
    (ell:ℝ) ≤ 2 * (100000000:ℝ) -
      Real.logb 2 (radialFactor 100000000 K 600000 η (revisedThreshold w x) L) -
      151906194 - 36 - 2 * Real.logb 2 (1 / ledgerPA) := by
  have he := benchmark_factor w x hK hK' hη hη' hc h hL hL'
  have hu := log_credit (x := 1/ledgerPA) (by norm_num [ledgerPA]) 41 (by norm_num [ledgerPA])
  norm_num only [Nat.cast_ofNat] at hu
  linarith only [he,hu,hlen]

end CVQKD.Discrete
