import CVQKD.Discrete.Synthesis.Canonical
import CVQKD.Discrete.Synthesis.Transfer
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

variable {K k q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

theorem RadialExpansion.subtract (h : RadialExpansion n η g ψ) (hn : 0 < n)
    (hη : η < 1) {S : Set ParameterMatrix} (hS : MeasurableSet S) :
    ψ - copyPiece n η g Sᶜ = copyPiece n η g S := by
  rw [← h.full,← (h.integral hn hη _).2,← (h.integral hn hη _).2,
    ← (h.integral hn hη _).2,setIntegral_univ]
  exact sub_eq_of_eq_add (integral_add_compl hS (h.integral hn hη S).1).symm

theorem RadialExpansion.bad_union (h : RadialExpansion n η g ψ) (hq : 0 < q) (hn : 4 ≤ n) (hη : η < 1)
    (A : ScoreTest n m l) (B : ScoreTest n m k) (hAB : ∀ r, A.accepted r ⊆ B.accepted r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : A.a ^ 2 ≤ A.h) (hb : B.a ^ 2 ≤ B.h)
    (L : Levels m →L[ℂ] Levels m) (hA : A.DiskBound s L) (hB : B.DiskBound t L)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : TraceClass.sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (u v : ℝ) :
    let S := excluded n (scoreTilt A hs ha) (scoreTilt B ht hb) (A.exponent s) (B.exponent t) u v
    retainedMass A L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
      (copyPiece n η g S) ≤
      (q * (Real.exp (-u) + Real.exp (-v))) * ∫ X in S, radialEnergy g X ∂truncatedMeasure n η := by
  let S := (scoreTilt A hs ha).bad n (A.exponent s) u
  let W := (scoreTilt B ht hb).bad n (B.exponent t) v
  have hS : MeasurableSet S := OpticalTilt.measurable_bad _ _ _ _
  have hW : MeasurableSet W := OpticalTilt.measurable_bad _ _ _ _
  have hd : Disjoint S (W \ S) := disjoint_sdiff_right
  have hx := h.transfer hn hη A hs ha L hA ρ hρ hk e₀ he₀ u hS inter_subset_left
  have hy := h.transfer hn hη B ht hb L hB ρ hρ hk e₀ he₀ v (hW.diff hS)
    (inter_subset_left.trans sdiff_subset)
  have hi := (h.integral (by omega) hη S).1
  have hp : copyPiece n η g (S ∪ (W \ S)) =
      copyPiece n η g S + copyPiece n η g (W \ S) := by
    simp_rw [← (h.integral (by omega) hη _).2]
    exact setIntegral_union hd (hW.diff hS) hi.integrableOn hi.integrableOn
  dsimp only [excluded]
  rw [show S ∪ W = S ∪ (W \ S) by ext; simp,hp,mul_add,
    setIntegral_union hd (hW.diff hS) h.energy.integrableOn h.energy.integrableOn]
  exact retained_pair A B hAB L _ (recoveryChannel_positive ρ hρ hk e₀ he₀)
    (recoveryChannel_trace ρ hρ hk e₀ he₀) _ _ _
    (closed_recovered_two_mode A hs ha L hA ρ hρ hk e₀ he₀ _).1
    (closed_recovered_two_mode A hs ha L hA ρ hρ hk e₀ he₀ _).1
    (closed_recovered_two_mode B ht hb L hB ρ hρ hk e₀ he₀ _).1
    (mul_pos (by exact_mod_cast hq) (Real.exp_pos _))
    (mul_pos (by exact_mod_cast hq) (Real.exp_pos _)) hx hy

end CVQKD.Discrete
