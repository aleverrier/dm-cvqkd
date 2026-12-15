import CVQKD.Components.OpticalRegrouping
import CVQKD.VirtualSymmetry.Geometry

/-! Literal one-copy honest amplitudes and ordinary complex volume.
These are coordinate equivalences on full spaces, not photon cutoffs. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Purification

private def oneCopyIndex : Fin 2 ≃ ABModes 1 where
  toFun i := (0,i)
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨r,i⟩; have : r = 0 := Fin.eq_zero r; subst r; rfl

def oneCopyABCoordinates : Amplitudes (ABModes 1) ≃ᵐ ℂ × ℂ :=
  ((MeasurableEquiv.toLp 2 ((ABModes 1) → ℂ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ABModes 1 => ℂ) oneCopyIndex).symm).trans
      MeasurableEquiv.finTwoArrow

@[simp] theorem oneCopyABCoordinates_apply (α : Amplitudes (ABModes 1)) :
    oneCopyABCoordinates α = (α (0,0), α (0,1)) := rfl

theorem oneCopyABCoordinates_measurePreserving :
    MeasurePreserving oneCopyABCoordinates volume volume :=
  (volume_preserving_finTwoArrow ℂ).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : ABModes 1 => ℂ) oneCopyIndex).symm.comp
      (complex_volume_preserving_ofLp (ABModes 1)))

theorem integral_oneCopyABCoordinates (f : ℂ × ℂ → ℂ) :
    (∫ α : Amplitudes (ABModes 1), f (α (0,0), α (0,1))) = ∫ z, f z :=
  oneCopyABCoordinates_measurePreserving.integral_comp oneCopyABCoordinates.measurableEmbedding f

def oneCopyAliceCoordinates : Amplitudes (Fin 1) ≃ᵐ ℂ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℂ)).symm.trans (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℂ))

@[simp] theorem oneCopyAliceCoordinates_apply (α : Amplitudes (Fin 1)) :
    oneCopyAliceCoordinates α = α 0 := rfl

theorem oneCopyAliceCoordinates_measurePreserving :
    MeasurePreserving oneCopyAliceCoordinates volume volume :=
  (volume_preserving_piUnique (fun _ : Fin 1 => ℂ)).comp (complex_volume_preserving_ofLp (Fin 1))

def oneModeAmplitude (z : ℂ) : Amplitudes (Fin 1) := WithLp.toLp 2 (fun _ => z)

@[simp] theorem oneModeAmplitude_apply (z : ℂ) (i : Fin 1) : oneModeAmplitude z i = z := rfl

theorem oneModeAmplitude_eq (α : Amplitudes (Fin 1)) : oneModeAmplitude (α 0) = α := by
  apply PiLp.ext
  intro i
  have : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem oneCopyAlice_norm_sq (α : Amplitudes (Fin 1)) : ‖α‖ ^ 2 = ‖α 0‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]

theorem oneCopyAB_norm_sq (α : Amplitudes (ABModes 1)) :
    ‖α‖ ^ 2 = ‖α (0,0)‖ ^ 2 + ‖α (0,1)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]

theorem opticalCoupling_full_one (Λ : ParameterMatrix) (α ζ : Amplitudes (ABModes 1)) :
    opticalCoupling 1 Λ (fullAmplitude 1 α ζ) =
      Λ 0 0 * conj (α (0,0)) * conj (α (0,1)) +
      Λ 0 1 * conj (α (0,0)) * conj (ζ (0,0)) +
      Λ 1 0 * conj (ζ (0,1)) * conj (α (0,1)) +
      Λ 1 1 * conj (ζ (0,1)) * conj (ζ (0,0)) := by
  simp only [opticalCoupling, Fin.sum_univ_one, Fin.sum_univ_two,
    fullAmplitude_inl_zero, fullAmplitude_inl_one, fullAmplitude_inr_zero,
    fullAmplitude_inr_one, add_assoc]

end CVQKD.Components
