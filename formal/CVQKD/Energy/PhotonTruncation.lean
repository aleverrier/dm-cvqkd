import CVQKD.Energy.OpticalDensity
import CVQKD.Energy.BallSpectrum

/-! The established physical photon cutoff on the completed tensor with Eve.
All bounds hold on arbitrary vectors and arbitrary positive trace-class inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical ENNReal
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem evePhotonCutoff_adjoint (K : ℕ) :
    (evePhotonCutoff (M := M) (E := E) K).adjoint = evePhotonCutoff K := by
  simp only [evePhotonCutoff, eveCutoffCoordinates, adjoint_comp, adjoint_adjoint]

theorem evePhotonCutoff_idempotent (K : ℕ) :
    evePhotonCutoff (M := M) (E := E) K ∘L evePhotonCutoff K = evePhotonCutoff K := by
  ext v d
  simp only [comp_apply, evePhotonCutoff_apply]
  split_ifs <;> rfl

theorem evePhotonComplement_apply (K : ℕ) (v : EveSpace (Occupation M) E)
    (d : Occupation M) :
    (1 - evePhotonCutoff K : EveSpace (Occupation M) E →L[ℂ] EveSpace (Occupation M) E) v d =
      if d.degree ≤ K then 0 else v d := by
  simp only [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, evePhotonCutoff_apply]
  split_ifs <;> simp

theorem evePhotonCutoff_norm_apply_le (K : ℕ) (v : EveSpace (Occupation M) E) :
    ‖evePhotonCutoff K v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro d
  rw [evePhotonCutoff_apply]
  split_ifs <;> simp

theorem evePhotonComplement_norm_apply_le (K : ℕ) (v : EveSpace (Occupation M) E) :
    ‖(1 - evePhotonCutoff K : EveSpace (Occupation M) E →L[ℂ] _) v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro d
  rw [evePhotonComplement_apply]
  split_ifs <;> simp

theorem evePhotonCutoff_norm_le (K : ℕ) :
    ‖evePhotonCutoff (M := M) (E := E) K‖ ≤ 1 :=
  opNorm_le_bound _ (by norm_num) (fun v => by
    simpa only [one_mul] using evePhotonCutoff_norm_apply_le K v)

theorem photonTruncate_positive (K : ℕ)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    Positive (photonTruncate K T) := sandwichMap_positive _ hT

theorem photonTruncate_trace_le (K : ℕ)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    realTrace (photonTruncate K T) ≤ realTrace T := by
  apply (sandwichMap_trace_le (evePhotonCutoff K) hT).trans
  have hp : ‖evePhotonCutoff (M := M) (E := E) K‖ ^ 2 ≤ 1 := by
    nlinarith [evePhotonCutoff_norm_le (M := M) (E := E) K,
      norm_nonneg (evePhotonCutoff (M := M) (E := E) K)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hT.trace_nonneg

theorem photonTruncate_supported (K : ℕ) (T : HermitianTC (EveSpace (Occupation M) E)) :
    sandwich (evePhotonCutoff K) (operator (photonTruncate K T)) =
      operator (photonTruncate K T) := by
  change operator (sandwichMap (evePhotonCutoff K) (sandwichMap (evePhotonCutoff K) T)) = _
  rw [sandwichMap_comp, evePhotonCutoff_idempotent]
  rfl

theorem eveCoordinate_photonComplement (K : ℕ) (e : E) (v : EveSpace (Occupation M) E) :
    eveCoordinate e ((1 - evePhotonCutoff K : EveSpace (Occupation M) E →L[ℂ] _) v) =
      (1 - photonCutoff M K : Space M →L[ℂ] _) (eveCoordinate e v) := by
  apply lp.ext
  funext d
  simp only [eveCoordinate_apply, sub_apply, one_apply_eq_self,
    lp.coeFn_sub, Pi.sub_apply, photonCutoff_apply, evePhotonCutoff_apply]
  split_ifs <;> simp

end CVQKD.Energy
