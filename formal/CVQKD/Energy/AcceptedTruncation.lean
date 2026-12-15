import CVQKD.Energy.AcceptedMass
import CVQKD.Energy.CrossTerm

/-! Actual accepted-output truncation in the integrated unhalved trace norm.
The cutoff is used only as a mathematical sandwich. Neither the input nor
its accepted output is normalized. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

omit [Nonempty M] [SeparableSpace E] in
theorem photonTruncation_decomposition (K : ℕ) (T : HermitianTC (EveSpace (Occupation M) E)) :
    T - photonTruncate K T = sandwichMap (1 - evePhotonCutoff K) T +
      symmetricCross T (evePhotonCutoff K) (1 - evePhotonCutoff K) := by
  rw [symmetricCross_eq_sandwich_sub, add_sub_cancel]
  have hi : sandwichMap (1 : EveSpace (Occupation M) E →L[ℂ] _) T = T := by
    apply operator_injective
    ext v : 1
    simp only [sandwichMap_operator, sandwich, adjoint_one, comp_apply, one_apply_eq_self]
  have hsum : evePhotonCutoff K + (1 - evePhotonCutoff K) =
      (1 : EveSpace (Occupation M) E →L[ℂ] EveSpace (Occupation M) E) := by abel
  rw [hsum, hi]
  change T - sandwichMap (evePhotonCutoff K) T = _
  abel

/-- The quantitative bound with no input energy, rank or symmetry premise. -/
theorem weightedTruncation_error (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {a : Amplitudes M → ℝ} (ha : Measurable a) (hb : AcceptanceBallBound M R a)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) (ht : realTrace T ≤ 1) :
    (∫ α, ‖weightedDensity M a T α - weightedDensity M a (photonTruncate K T) α‖) ≤
      photonBallTail (Fintype.card M) (K + 1) R +
        2 * Real.sqrt (photonBallTail (Fintype.card M) (K + 1) R) := by
  let P : EveSpace (Occupation M) E →L[ℂ] EveSpace (Occupation M) E := evePhotonCutoff K
  let C : EveSpace (Occupation M) E →L[ℂ] EveSpace (Occupation M) E := 1 - P
  let H := symmetricCross T P C
  let pLow := ∫ α, realTrace (weightedDensity M a (sandwichMap P T) α)
  let pHigh := ∫ α, realTrace (weightedDensity M a (sandwichMap C T) α)
  let q := photonBallTail (Fintype.card M) (K + 1) R
  have hpT := sandwichMap_positive P hT
  have hcT := sandwichMap_positive C hT
  have hi (S : HermitianTC (EveSpace (Occupation M) E)) := integrable_weightedDensity ha hb.unit S
  have hil := (traceCLM (H := E)).integrable_comp (hi (sandwichMap P T))
  have hih := (traceCLM (H := E)).integrable_comp (hi (sandwichMap C T))
  have hiH := (hi H).norm
  have hp0 : 0 ≤ pLow := integral_nonneg (fun α =>
    (weightedDensity_positive (fun β => (hb β).1) hpT α).trace_nonneg)
  have hp1 : pLow ≤ 1 := (integral_weightedDensity_trace_le ha hb.unit hpT).trans
    ((photonTruncate_trace_le K hT).trans ht)
  have hq0 : 0 ≤ pHigh := integral_nonneg (fun α =>
    (weightedDensity_positive (fun β => (hb β).1) hcT α).trace_nonneg)
  have hq1 : pHigh ≤ q := (integral_weighted_high_trace_le K hR ha hb hT).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (photonBallTail_nonneg _ _ _))
  have hx := integral_symmetricCross_norm_le volume (weightedDensityMap a)
    (fun α S hS => weightedDensity_positive (fun β => (hb β).1) hS α) hT P C hil hih hiH
  have he (α : Amplitudes M) : weightedDensity M a T α -
      weightedDensity M a (photonTruncate K T) α =
        weightedDensity M a (sandwichMap C T) α + weightedDensity M a H α := by
    rw [← weightedDensity_sub, photonTruncation_decomposition]
    exact (weightedDensityMap a α).map_add _ _
  calc
    _ ≤ ∫ α, (realTrace (weightedDensity M a (sandwichMap C T) α) +
        ‖weightedDensity M a H α‖) := by
      apply integral_mono ((hi T).sub (hi (photonTruncate K T))).norm (hih.add hiH)
      intro α
      change ‖weightedDensity M a T α - weightedDensity M a (photonTruncate K T) α‖ ≤
        realTrace (weightedDensity M a (sandwichMap C T) α) + ‖weightedDensity M a H α‖
      rw [he]
      exact (norm_add_le _ _).trans_eq (congrArg (fun r => r + ‖weightedDensity M a H α‖)
        (weightedDensity_positive (fun β => (hb β).1) hcT α).traceNorm_eq)
    _ = pHigh + ∫ α, ‖weightedDensity M a H α‖ := integral_add hih hiH
    _ ≤ pHigh + 2 * Real.sqrt (pLow * pHigh) := add_le_add_right hx pHigh
    _ ≤ q + 2 * Real.sqrt q := by
      have hm0 : pLow * pHigh ≤ pHigh := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp1 hq0
      have hm : pLow * pHigh ≤ q := hm0.trans hq1
      exact add_le_add hq1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num))

end CVQKD.Energy
