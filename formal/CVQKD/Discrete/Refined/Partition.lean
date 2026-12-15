import CVQKD.Discrete.Contracted.Endpoint
import CVQKD.Discrete.Correction.Security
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

theorem partition_sqrt {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (a*x) + Real.sqrt (b*y) ≤ Real.sqrt ((a+b)*(x+y)) := by
  rw [Real.sqrt_mul ha,Real.sqrt_mul hb,Real.sqrt_mul (add_nonneg ha hb)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have he : a+b = (Real.sqrt a)^2 + (Real.sqrt b)^2 := by
    rw [Real.sq_sqrt ha,Real.sq_sqrt hb]
  have hf : x+y = (Real.sqrt x)^2 + (Real.sqrt y)^2 := by
    rw [Real.sq_sqrt hx,Real.sq_sqrt hy]
  rw [he,hf]
  nlinarith only [sq_nonneg (Real.sqrt a * Real.sqrt y - Real.sqrt b * Real.sqrt x)]

variable {K j : ℕ} {η : ℝ} {g : ArrayCoeff K j} {ψ : Joint n (CanonicalCopy n)}

def radialError (n K j : ℕ) (η u v δ : ℝ) (L : Levels m →L[ℂ] Levels m) :=
  (Real.exp (-u) + Real.exp (-v)) / (1 - errorBound n (K+j-1) η) +
    radialBudget n K j η * (frameConstant n L * δ)

theorem RadialExpansion.combine (h : RadialExpansion n η g ψ) (hn : 4 ≤ n) (hj : 0 < j)
    (h0 : 0 < η) (h1 : η < 1) (u v : ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (L : Levels m →L[ℂ] Levels m) {S : Set ParameterMatrix} (hS : MeasurableSet S) :
    Real.sqrt ((j * (Real.exp (-u) + Real.exp (-v))) *
      ∫ Λ in S, radialEnergy g Λ ∂truncatedMeasure n η) +
    Real.sqrt (keptCost n η g Sᶜ * (frameConstant n L * δ)) ≤
      Real.sqrt (radialError n K j η u v δ L) := by
  have ht := normalizingMass_pos n hn h0 h1
  have ha : 0 ≤ (j:ℝ) * (Real.exp (-u) + Real.exp (-v)) := by positivity
  have hb : 0 ≤ normalizingMass n η * (frameConstant n L * δ) := by
    unfold frameConstant
    positivity
  have hx (G : Set ParameterMatrix) :
      0 ≤ ∫ Λ in G, radialEnergy g Λ ∂truncatedMeasure n η :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [keptCost,mul_right_comm (normalizingMass n η)]
  refine (partition_sqrt ha hb (hx S) (hx Sᶜ)).trans (Real.sqrt_le_sqrt ?_)
  rw [integral_add_compl hS h.energy]
  refine (mul_le_mul_of_nonneg_left h.cost (add_nonneg ha hb)).trans_eq ?_
  have hjr : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  unfold radialError radialBudget
  rw [add_mul,← mul_div_assoc,mul_one,mul_div_mul_left _ _ hjr]
  ring

theorem radialFactor_pos (hn : 4 ≤ n) (hj : 0 < j) (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n (K+j-1) η < 1) {R : ℝ} (hR : 0 < R)
    {L : Levels m →L[ℂ] Levels m} (hL : L ≠ 0) : 0 < radialFactor n K j η R L := by
  have ht := normalizingMass_pos n hn h0 h1
  have he := sub_pos.mpr herr
  have hl := norm_pos_iff.mpr hL
  unfold radialFactor radialBudget filterConstant frameConstant
  positivity

end CVQKD.Discrete
