import CVQKD.Discrete.Protocol.Split
import CVQKD.Discrete.Protocol.Covariance

/-! Two overlapping rejection criteria, with a single coefficient budget. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution
  CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ}

open CVQKD.TraceClass CVQKD.Invariant
variable {m l k K : ℕ} {η : ℝ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A component is removed if either of the two exponential tests succeeds.
Both tests may use the same physical acceptance event by their extra field. -/
def excluded (n : ℕ) (A B : OpticalTilt) (P Q u v : ℝ) :=
  A.bad n P u ∪ B.bad n Q v

theorem bad_union (hn : 4 ≤ n) (hη : η < 1)
    (A : ScoreTest n m l) (B : ScoreTest n m k) (hAB : ∀ r, A.accepted r ⊆ B.accepted r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : A.a ^ 2 ≤ A.h) (hb : B.a ^ 2 ≤ B.h)
    (L : Levels m →L[ℂ] Levels m) (hA : A.DiskBound s L) (hB : B.DiskBound t L)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : TraceClass.sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (b : ParameterMatrix → ℂ) (hi : Integrable b (truncatedMeasure n η))
    (h2 : Integrable (fun X => ‖b X‖ ^ 2) (truncatedMeasure n η))
    (u v : ℝ) :
    let S := excluded n (scoreTilt A hs ha) (scoreTilt B ht hb) (A.exponent s) (B.exponent t) u v
    retainedMass A L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
      (physicalEveEquiv n (piece n η b S)) ≤
      (Real.exp (-u) + Real.exp (-v)) * ∫ X in S, ‖b X‖ ^ 2 ∂truncatedMeasure n η := by
  let S := (scoreTilt A hs ha).bad n (A.exponent s) u
  let W := (scoreTilt B ht hb).bad n (B.exponent t) v
  have hS : MeasurableSet S := OpticalTilt.measurable_bad _ _ _ _
  have hW : MeasurableSet W := OpticalTilt.measurable_bad _ _ _ _
  have hd : Disjoint S (W \ S) := disjoint_sdiff_right
  have hx := physical_transfer hn hη A hs ha L hA ρ hρ hk e₀ he₀ b hi h2 u hS inter_subset_left
  have hy := physical_transfer hn hη B ht hb L hB ρ hρ hk e₀ he₀ b hi h2 v (hW.diff hS)
    (inter_subset_left.trans sdiff_subset)
  have hc := integrable_expansion (n := n) (by omega)
    (show ∀ᵐ X ∂truncatedMeasure n η, X ∈ matrixBall from
      (ae_restrict_mem (measurableSet_truncatedDomain η)).mono
        (fun _ hx => truncatedDomain_subset_matrixBall hη hx)) hi
  have hp : piece n η b (S ∪ (W \ S)) = piece n η b S + piece n η b (W \ S) :=
    setIntegral_union hd (hW.diff hS) hc.integrableOn hc.integrableOn
  dsimp only [excluded]
  rw [show S ∪ W = S ∪ (W \ S) by ext; simp, hp, map_add,
    setIntegral_union hd (hW.diff hS) h2.integrableOn h2.integrableOn]
  exact retained_pair A B hAB L _ (recoveryChannel_positive ρ hρ hk e₀ he₀)
    (recoveryChannel_trace ρ hρ hk e₀ he₀) _ _ _
    (closed_recovered_two_mode A hs ha L hA ρ hρ hk e₀ he₀ _).1
    (closed_recovered_two_mode A hs ha L hA ρ hρ hk e₀ he₀ _).1
    (closed_recovered_two_mode B ht hb L hB ρ hρ hk e₀ he₀ _).1
    (Real.exp_pos _) (Real.exp_pos _) hx hy

/-- The excluded part is controlled in the physical, recovered, accepted
quadratic form. The integral on the right charges only that part. -/
theorem canonical_exclusion (hn : 4 ≤ n) (h0 : 0 < η) (hη : η < 1) (herr : errorBound n K η < 1)
    (A : ScoreTest n m l) (B : ScoreTest n m k) (hAB : ∀ r, A.accepted r ⊆ B.accepted r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : A.a ^ 2 ≤ A.h) (hb : B.a ^ 2 ≤ B.h)
    (L : Levels m →L[ℂ] Levels m) (hA : A.DiskBound s L) (hB : B.DiskBound t L)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : TraceClass.sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (htr : (TraceClass.trace ρ).re ≤ 1) (u v : ℝ) :
    let S := excluded n (scoreTilt A hs ha) (scoreTilt B ht hb) (A.exponent s) (B.exponent t) u v
    ∃ b : ParameterMatrix → ℂ, Integrable b (truncatedMeasure n η) ∧
      Integrable (fun X => ‖b X‖ ^ 2) (truncatedMeasure n η) ∧
      (∫ X, ‖b X‖ ^ 2 ∂truncatedMeasure n η) ≤ 1 / (1 - errorBound n K η) ∧
      canonicalInput n K ρ = physicalEveEquiv n (piece n η b S + piece n η b Sᶜ) ∧
      retainedMass A L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
        (canonicalInput n K ρ - physicalEveEquiv n (piece n η b Sᶜ)) ≤
        (Real.exp (-u) + Real.exp (-v)) * ∫ X in S, ‖b X‖ ^ 2 ∂truncatedMeasure n η := by
  let S := excluded n (scoreTilt A hs ha) (scoreTilt B ht hb) (A.exponent s) (B.exponent t) u v
  have hS : MeasurableSet S := (OpticalTilt.measurable_bad _ _ _ _).union
    (OpticalTilt.measurable_bad _ _ _ _)
  obtain ⟨w,hi,h2,hbnd,he⟩ := canonical_expansion hn h0 hη herr ρ hρ hk htr
  let b := expansionCoeff w
  have hc := integrable_expansion (n := n) (by omega)
    (show ∀ᵐ X ∂truncatedMeasure n η, X ∈ matrixBall from
      (ae_restrict_mem (measurableSet_truncatedDomain η)).mono
        (fun _ hx => truncatedDomain_subset_matrixBall hη hx)) hi
  have hid : canonicalInput n K ρ = physicalEveEquiv n (piece n η b S + piece n η b Sᶜ) := by
    unfold canonicalInput piece
    rw [integral_add_compl hS hc, he]
  refine ⟨b,hi,h2,hbnd,hid,?_⟩
  rw [hid,map_add,add_sub_cancel_right]
  exact bad_union hn hη A B hAB hs ht ha hb L hA hB ρ hρ hk e₀ he₀ b hi h2 u v

end CVQKD.Discrete
