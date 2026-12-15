import CVQKD.VirtualSymmetry.ControlledPhysicalTransport
import CVQKD.VirtualSymmetry.CanonicalComparisonBase

/-! Quadratic realization of the probability of a recovery branch. The
operator constructed here only represents its trace. The state-valued
output is still the actual channel block. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def branchForm (φ : TC H →ₗ[ℂ] ℂ) : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => φ (rankOneTC y x))
    (by
      intro x y z
      rw [← map_add]
      apply congrArg φ
      apply Subtype.ext
      change rankOne ℂ z (x + y) = rankOne ℂ z x + rankOne ℂ z y
      rw [map_add])
    (by
      intro c x y
      rw [← map_smul]
      apply congrArg φ
      apply Subtype.ext
      change rankOne ℂ y (c • x) = conj c • rankOne ℂ y x
      rw [map_smulₛₗ])
    (by
      intro x y z
      rw [← map_add]
      apply congrArg φ
      apply Subtype.ext
      change rankOne ℂ (y + z) x = rankOne ℂ y x + rankOne ℂ z x
      rw [map_add, _root_.add_apply])
    (by
      intro c x y
      rw [← map_smul]
      apply congrArg φ
      apply Subtype.ext
      change rankOne ℂ (c • y) x = c • rankOne ℂ y x
      rw [map_smul, _root_.smul_apply])

omit [CompleteSpace H] in
theorem form_hermitian (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (h : ∀ x, (B x x).im = 0)
    (x y : H) : conj (B y x) = B x y := by
  have ha := h (x + y)
  have hi := h (x + Complex.I • y)
  simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_I, RingHom.id_apply, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, h] at ha hi
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

omit [CompleteSpace H] in
theorem form_bound (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (h : ∀ x, (B x x).im = 0)
    (hp : ∀ x, 0 ≤ (B x x).re) (hu : ∀ x, (B x x).re ≤ ‖x‖ ^ 2)
    (x y : H) : ‖B x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
  let core : PreInnerProductSpace.Core ℂ H := {
    inner := fun u v => B u v
    conj_inner_symm := form_hermitian B h
    re_inner_nonneg := hp
    add_left := fun u v z => by rw [map_add, LinearMap.add_apply]
    smul_left := fun u v r => by rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] }
  have hc : ‖B x y‖ * ‖B y x‖ ≤ (B x x).re * (B y y).re :=
    @InnerProductSpace.Core.inner_mul_inner_self_le ℂ H _ _ _ core x y
  have hn : ‖B y x‖ = ‖B x y‖ := by
    rw [← form_hermitian B h x y, Complex.norm_conj]
  rw [hn, ← sq] at hc
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact hc.trans (mul_le_mul (hu x) (hu y) (hp y) (sq_nonneg _))

/-- A positive trace functional dominated by the input trace on pure states
has a bounded Hilbert-space square root, also in infinite dimension. -/
theorem exists_branch_root (φ : TC H →ₗ[ℂ] ℂ)
    (hr : ∀ z, (φ (rankOneTC z z)).im = 0) (hp : ∀ z, 0 ≤ (φ (rankOneTC z z)).re)
    (hu : ∀ z, (φ (rankOneTC z z)).re ≤ ‖z‖ ^ 2) :
    ∃ R : H →L[ℂ] H, ∀ z, ‖R z‖ ^ 2 = (φ (rankOneTC z z)).re := by
  let B := (branchForm φ).mkContinuous₂ 1 (form_bound (branchForm φ) hr hp hu)
  let A := continuousLinearMapOfBilin B
  have he (z : H) : inner ℂ (A z) z = φ (rankOneTC z z) :=
    continuousLinearMapOfBilin_apply B z z
  have ha : A.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro z
    rw [he]
    exact ⟨Complex.ext rfl (hr z).symm, hp z⟩
  refine ⟨CFC.sqrt A, fun z => ?_⟩
  rw [← positive_sqrt_diagonal ha, ← inner_conj_symm z (A z), Complex.conj_re, he]

end CVQKD.Discrete
