import CVQKD.Discrete.Assembly.Wave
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

def frameConstant (n : ℕ) (L : Levels m →L[ℂ] Levels m) : ℝ := (‖L‖^2)^n

def filterConstant (n : ℕ) (L : Levels m →L[ℂ] Levels m) (R : ℝ) :=
  frameConstant n L * (R/4)

theorem single_row {v : J → H} {c : ℝ} {ρ : HermitianTC H} (ht : realTrace ρ = 1)
    (h : (∑ j, rankOne ℂ (v j) (v j)) ≤ c • operator ρ) (j : J) :
    ‖v j‖^2 ≤ c := by
  have hp : Positive (c • ρ - ∑ j, rankOneHermitian (v j)) := by
    rw [← operator_le_iff_positive_sub,map_smul,map_sum]
    exact h
  have hh := hp.trace_nonneg
  simp only [map_sub,map_smul,map_sum,rankOneHermitian_trace,smul_eq_mul,ht,mul_one] at hh
  exact (Finset.single_le_sum (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (sub_nonneg.mp hh)

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
  {R : ℝ} (hR : 0 < R)
include hΛ hn

theorem unfiltered_bound (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (r : Words n m) (y : Outcome n) :
    ‖rotatedRow L U (originalWave n Λ) r y‖^2 ≤ frameConstant n L := by
  let V := secondQuantizationEquiv U
  let t := outcomeAction n U y
  let A := bobAmplitude n Λ t
  let v (k : Words n m) := A (star (V (aliceSample L k)))
  have hb : (∑ k, rankOne ℂ (v k) (v k)) ≤
      frameConstant n L • operator (bobConditional n Λ t) := by
    rw [bobAmplitude_density hΛ]
    exact rankSum_le v A _ (rotated_frame L V A)
  change ‖bobFactor Λ t • v r‖^2 ≤ _
  rw [norm_smul,mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (bobFactor_le hΛ t)).trans
    (single_row (bobConditional_trace n hn Λ hΛ t) hb r)

include hR in
theorem protected_bound (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (r : Words n m) (y : Outcome n) :
    ‖rotatedRow L U (filteredWave n R Λ) r y‖^2 ≤ filterConstant n L R := by
  rw [rotatedRow,filteredWave,dif_pos (scaled_marginal_positive hΛ hn hR),
    smul_apply,norm_smul,mul_pow]
  refine (mul_le_of_le_one_left (sq_nonneg _) (bobFactor_le hΛ _)).trans ?_
  exact single_row (eveMarginal_trace n hn Λ hΛ)
    (filtered_frame hΛ hn hR L (secondQuantizationEquiv U) (outcomeAction n U y)) r

end CVQKD.Discrete
