import CVQKD.Discrete.Projection.Trace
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

/-- A pointwise scalar parameter test. No input state, adversary,
basis, averaging, or infinite sum is part of this test. -/
def ThermalTest (n : ℕ) (η R δ : ℝ) (G : Set ParameterMatrix) : Prop :=
  ∀ Λ ∈ truncatedDomain η, Λ ∈ G → ∃ x a b c : ℝ,
    0 ≤ x ∧ x ≤ 2 ∧ a.HolderConjugate b ∧ x*a < 1 ∧ 0 < c ∧
      errorFormula n Λ R x a b c ≤ δ

/-- Common analytic interface for different estimates of this filter. -/
def FilterTest (n : ℕ) (η R δ : ℝ) (G : Set ParameterMatrix) : Prop :=
  ∀ Λ ∈ truncatedDomain η, Λ ∈ G → ∀ (hn : 0 < n)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hR : 0 < R),
    filterCost hn hΛ hR (chosenBasis (Space (Fin n))) ≤ ENNReal.ofReal δ

theorem ThermalTest.check {η R δ : ℝ} {G : Set ParameterMatrix} (h : ThermalTest n η R δ G) :
    FilterTest n η R δ G := by
  intro Λ hΛ hG hn hp hR
  obtain ⟨x,a,b,c,hx,hx',hab,hm,hc,he⟩ := h Λ hΛ hG
  exact (gaussian_error hn hp _ hR hx hx' hab hm hc).trans (ENNReal.ofReal_le_ofReal he)

def comparisonFactor (n K : ℕ) (η R : ℝ) (L : Levels m →L[ℂ] Levels m) :=
  expansionBudget n K η * filterConstant n L R

def comparisonLoss (n K : ℕ) (η δ : ℝ) (L : Levels m →L[ℂ] Levels m) :=
  expansionBudget n K η * (frameConstant n L * δ)

theorem comparisonLoss_nonneg {K : ℕ} (hn : 4 ≤ n) {η δ : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (hd : 0 ≤ δ) (L : Levels m →L[ℂ] Levels m) :
    0 ≤ comparisonLoss n K η δ L := by
  have ht := normalizingMass_pos n hn h0 h1
  have hf := sub_pos.mpr herr
  unfold comparisonLoss expansionBudget frameConstant
  positivity

theorem comparisonFactor_pos {K : ℕ} (hn : 4 ≤ n) {η R : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (hR : 0 < R) {L : Levels m →L[ℂ] Levels m} (hl : L ≠ 0) :
    0 < comparisonFactor n K η R L := by
  have ht := normalizingMass_pos n hn h0 h1
  have hf := sub_pos.mpr herr
  have hw := norm_pos_iff.mpr hl
  unfold comparisonFactor expansionBudget filterConstant frameConstant
  positivity

end CVQKD.Discrete
