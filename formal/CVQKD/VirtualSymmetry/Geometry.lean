import CVQKD.Invariant.Definitions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi

/-! Continuous heterodyne record geometry, with ordinary real/imaginary volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Matrix
namespace CVQKD.VirtualSymmetry

abbrev Outcome (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Literal real/imaginary coordinates, as a real Hilbert isometry. -/
def realCoordinates (M : Type*) [Fintype M] :
    EuclideanSpace ℂ M ≃ₗᵢ[ℝ] EuclideanSpace ℝ (M × Fin 2) :=
  ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : M =>
      Complex.orthonormalBasisOneI.repr).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : M) (_ : Fin 2) => ℝ)).symm).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd M (Fin 2)))

@[simp] theorem realCoordinates_apply_zero (M : Type*) [Fintype M]
    (z : EuclideanSpace ℂ M) (i : M) : realCoordinates M z (i, 0) = (z i).re := by
  simp [realCoordinates, LinearIsometryEquiv.piLpCongrLeft_apply,
    Complex.orthonormalBasisOneI_repr_apply, Sigma.uncurry]

@[simp] theorem realCoordinates_apply_one (M : Type*) [Fintype M]
    (z : EuclideanSpace ℂ M) (i : M) : realCoordinates M z (i, 1) = (z i).im := by
  simp [realCoordinates, LinearIsometryEquiv.piLpCongrLeft_apply,
    Complex.orthonormalBasisOneI_repr_apply, Sigma.uncurry]

/-- The chosen Hilbert volume is exactly Lebesgue measure in the displayed
real/imaginary coordinates; the target volume is the product of 2|M| real volumes. -/
theorem realCoordinates_measurePreserving (M : Type*) [Fintype M] :
    MeasurePreserving (fun z : EuclideanSpace ℂ M =>
      WithLp.ofLp (realCoordinates M z)) volume volume :=
  (PiLp.volume_preserving_ofLp (M × Fin 2)).comp (realCoordinates M).measurePreserving

private def realIndexEquiv (M : Type*) : M ⊕ M ≃ M × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv p := by cases p <;> simp
  right_inv p := by rcases p with ⟨i, k⟩; fin_cases k <;> simp

/-- Real and imaginary vectors separately, with their ordinary product volumes. -/
theorem realImagVectors_measurePreserving (M : Type*) [Fintype M] :
    MeasurePreserving (fun z : EuclideanSpace ℂ M =>
      ((fun i => (z i).re), (fun i => (z i).im))) volume (volume.prod volume) := by
  have hp := ((volume_measurePreserving_sumPiEquivProdPi (fun _ : M ⊕ M => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : M × Fin 2 => ℝ)
      (realIndexEquiv M)).symm).comp (realCoordinates_measurePreserving M)
  convert hp using 1 <;> rfl

private def piComplexRealProd (M : Type*) : (M → ℂ) ≃ᵐ ((M → ℝ) × (M → ℝ)) :=
  (MeasurableEquiv.piCongrRight (fun _ : M => Complex.measurableEquivRealProd)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ M)

private theorem piComplexRealProd_measurePreserving (M : Type*) [Fintype M] :
    MeasurePreserving (piComplexRealProd M) volume (volume.prod volume) :=
  (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ M).comp
    (volume_preserving_pi (fun _ : M => Complex.volume_preserving_equiv_real_prod))

/-- Complex Euclidean volume agrees with the product of the ordinary complex
Lebesgue measures. This is proved through literal real/imaginary coordinates. -/
theorem complex_volume_preserving_ofLp (M : Type*) [Fintype M] :
    MeasurePreserving (@WithLp.ofLp 2 (M → ℂ)) volume volume := by
  have hp := (piComplexRealProd_measurePreserving M).symm.comp
    (realImagVectors_measurePreserving M)
  convert hp using 1
  ext z i
  exact (Complex.eta (z i)).symm

theorem complex_volume_preserving_toLp (M : Type*) [Fintype M] :
    MeasurePreserving (@WithLp.toLp 2 (M → ℂ)) volume volume :=
  (show MeasurePreserving (MeasurableEquiv.toLp 2 (M → ℂ)).symm volume volume from
    complex_volume_preserving_ofLp M).symm

private def amplitudeLinearEquiv (M : Type*) [Fintype M] [DecidableEq M]
    (U : Matrix.unitaryGroup M ℂ) : EuclideanSpace ℂ M ≃ₗ[ℂ] EuclideanSpace ℂ M :=
  (WithLp.linearEquiv 2 ℂ (M → ℂ)).trans
    ((Matrix.UnitaryGroup.toLinearEquiv U).trans (WithLp.linearEquiv 2 ℂ (M → ℂ)).symm)

private theorem amplitudeLinearEquiv_inner (M : Type*) [Fintype M] [DecidableEq M]
    (U : Matrix.unitaryGroup M ℂ) (x y : EuclideanSpace ℂ M) :
    inner ℂ (amplitudeLinearEquiv M U x) (amplitudeLinearEquiv M U y) = inner ℂ x y := by
  change inner ℂ (WithLp.toLp 2 (U.val *ᵥ WithLp.ofLp x))
    (WithLp.toLp 2 (U.val *ᵥ WithLp.ofLp y)) = inner ℂ x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_mulVec]
  rw [dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec]
  have hU : U.valᴴ * U.val = 1 := U.property.1
  rw [hU, one_mulVec, dotProduct_comm]

/-- Literal unitary matrix multiplication on any finite set of optical modes. -/
def unitaryAmplitude (M : Type*) [Fintype M] [DecidableEq M]
    (U : Matrix.unitaryGroup M ℂ) : EuclideanSpace ℂ M ≃ₗᵢ[ℂ] EuclideanSpace ℂ M :=
  (amplitudeLinearEquiv M U).isometryOfInner (amplitudeLinearEquiv_inner M U)

@[simp] theorem unitaryAmplitude_apply (M : Type*) [Fintype M] [DecidableEq M]
    (U : Matrix.unitaryGroup M ℂ) (x : EuclideanSpace ℂ M) :
    unitaryAmplitude M U x = WithLp.toLp 2 (U.val *ᵥ WithLp.ofLp x) := rfl

/-- The record action is literal multiplication by U in its specified coordinates. -/
def outcomeAction (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) :
    Outcome n ≃ₗᵢ[ℂ] Outcome n := unitaryAmplitude (Fin n) U

@[simp] theorem outcomeAction_apply (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n)
    (x : Outcome n) : outcomeAction n U x = WithLp.toLp 2 (U.val *ᵥ WithLp.ofLp x) := rfl

/-- The same action on the underlying real Hilbert space. -/
def outcomeActionReal (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) :
    Outcome n ≃ₗᵢ[ℝ] Outcome n where
  toLinearEquiv := (outcomeAction n U).toLinearEquiv.restrictScalars ℝ
  norm_map' := (outcomeAction n U).norm_map

theorem outcomeAction_measurePreserving (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) :
    MeasurePreserving (outcomeAction n U) volume volume :=
  (outcomeActionReal n U).measurePreserving

theorem outcomeAction_symm_measurePreserving (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) :
    MeasurePreserving (outcomeAction n U).symm volume volume :=
  (outcomeActionReal n U).symm.measurePreserving

/-- Both honest records are retained and acted on by the same unitary. -/
def recordAction (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) :
    (Outcome n × Outcome n) ≃ᵐ (Outcome n × Outcome n) :=
  MeasurableEquiv.prodCongr
    ((outcomeAction n U).toHomeomorph.toMeasurableEquiv)
    ((outcomeAction n U).toHomeomorph.toMeasurableEquiv)

@[simp] theorem recordAction_apply (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n)
    (z : Outcome n × Outcome n) :
    recordAction n U z = (outcomeAction n U z.1, outcomeAction n U z.2) := rfl

theorem recordAction_measurePreserving (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) :
    MeasurePreserving (recordAction n U) (volume.prod volume) (volume.prod volume) :=
  (outcomeAction_measurePreserving n U).prod (outcomeAction_measurePreserving n U)

theorem recordAction_symm_measurePreserving (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) :
    MeasurePreserving (recordAction n U).symm (volume.prod volume) (volume.prod volume) :=
  (recordAction_measurePreserving n U).symm

end CVQKD.VirtualSymmetry
