import CVQKD.Discrete.Synthesis.Tilt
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

open Set

variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

theorem RadialExpansion.transfer (h : RadialExpansion n η g ψ) (hn : 4 ≤ n) (hη : η < 1)
    (A : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : A.a ^ 2 ≤ A.h)
    (L : Levels m →L[ℂ] Levels m) (hL : A.DiskBound s L)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : TraceClass.sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (u : ℝ) {S : Set ParameterMatrix} (hS : MeasurableSet S)
    (hbad : S ∩ truncatedDomain η ⊆ (scoreTilt A hs ha).bad n (A.exponent s) u) :
    retainedMass A L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
      (copyPiece n η g S) ≤
      (q * Real.exp (-u)) * ∫ X in S, radialEnergy g X ∂truncatedMeasure n η := by
  refine (closed_recovered_two_mode A hs ha L hL ρ hρ hk e₀ he₀ _).2.trans ?_
  have hi : ((manuscriptMeasure n).restrict (S ∩ truncatedDomain η)) =
      (truncatedMeasure n η).restrict S := (Measure.restrict_restrict hS).symm
  have hh (i : Fin (K+1) × Fin q) := (scoreTilt A hs ha).bad_bound hn
    (hS.inter (measurableSet_truncatedDomain η))
    (inter_subset_right.trans (truncatedDomain_subset_matrixBall hη)) (g i)
    (by rw [IntegrableOn,hi]; exact (h.first i).restrict)
    (by rw [IntegrableOn,hi]; exact (h.second i).restrict) (A.exponent s) u hbad
  simp_rw [hi] at hh
  have he := (tilted_synthesis (by omega) hs ha
    (fun i => physicalEveEquiv n (piece n η (g i) S))).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hh i)) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos (A.exponent s)).le).trans_eq ?_
  unfold radialEnergy
  rw [integral_finsetSum _ (fun i _ => (h.second i).integrableOn),← Finset.mul_sum,
    mul_left_comm (Real.exp _),← mul_assoc (Real.exp _), ← Real.exp_add,
    show A.exponent s + -(A.exponent s + u) = -u by ring,mul_assoc]

end CVQKD.Discrete
