import CVQKD.Invariant.CutoffContinuity
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

abbrev CutoffIndex := {d : Occupation M // d.degree ≤ K}

instance cutoffIndex_finite : Finite (CutoffIndex M K) :=
  (Finsupp.finite_of_degree_le (σ := M) K).to_subtype

instance cutoffIndex_fintype : Fintype (CutoffIndex M K) := Fintype.ofFinite _

instance cutoffIndex_nonempty : Nonempty (CutoffIndex M K) := ⟨⟨0, by simp⟩⟩

def photonCutoff : Space M →L[ℂ] Space M :=
  occupationProjection (fun d : Occupation M => d.degree ≤ K)

def cutoffIncludeLinear : EuclideanSpace ℂ (CutoffIndex M K) →ₗ[ℂ] Space M where
  toFun x := ∑ a, x a • occupationKet a.val
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem cutoffIncludeLinear_inner (x y : EuclideanSpace ℂ (CutoffIndex M K)) :
    inner ℂ (cutoffIncludeLinear M K x) (cutoffIncludeLinear M K y) = inner ℂ x y := by
  simp only [cutoffIncludeLinear, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, occupationKet_inner, Subtype.val_inj,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    PiLp.inner_apply, RCLike.inner_apply]

/-- Actual occupation inclusion, with no change of Hilbert-space norm. -/
def cutoffInclude : EuclideanSpace ℂ (CutoffIndex M K) →ₗᵢ[ℂ] Space M :=
  (cutoffIncludeLinear M K).isometryOfInner (cutoffIncludeLinear_inner M K)

theorem cutoffInclude_eq_sum (x : EuclideanSpace ℂ (CutoffIndex M K)) :
    cutoffInclude M K x = ∑ a, x a • occupationKet a.val := rfl

theorem cutoffInclude_apply (x : EuclideanSpace ℂ (CutoffIndex M K)) (d : Occupation M) :
    cutoffInclude M K x d = if h : d.degree ≤ K then x ⟨d,h⟩ else 0 := by
  simp only [cutoffInclude_eq_sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, occupationKet_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · rw [Finset.sum_eq_single (⟨d,hd⟩ : CutoffIndex M K)]
    · simp
    · intro a _ ha
      have hne : a.val ≠ d := fun h => ha (Subtype.ext h)
      simp [Ne.symm hne]
    · simp
  · apply Finset.sum_eq_zero
    intro a _
    have hne : a.val ≠ d := fun h => hd (h ▸ a.property)
    simp [Ne.symm hne]

theorem photonCutoff_include (x : EuclideanSpace ℂ (CutoffIndex M K)) :
    photonCutoff M K (cutoffInclude M K x) = cutoffInclude M K x := by
  apply lp.ext
  funext d
  simp only [photonCutoff, occupationProjection_apply, cutoffInclude_apply]
  split_ifs <;> rfl

/-- Coordinates of the actual cutoff, used also for supported side-information
operators once the finite-input Hilbert direct-sum bridge is proved. -/
def cutoffCoordinates (x : Space M) : EuclideanSpace ℂ (CutoffIndex M K) :=
  WithLp.toLp 2 (fun a => x a.val)

theorem cutoffInclude_coordinates (x : Space M) :
    cutoffInclude M K (cutoffCoordinates M K x) = photonCutoff M K x := by
  apply lp.ext
  funext d
  simp only [cutoffInclude_apply, photonCutoff, occupationProjection_apply]
  split_ifs <;> rfl

theorem cutoffCoordinates_include (x : EuclideanSpace ℂ (CutoffIndex M K)) :
    cutoffCoordinates M K (cutoffInclude M K x) = x := by
  ext a
  change cutoffInclude M K x a.val = x a
  rw [cutoffInclude_apply, dif_pos a.property]

theorem cutoffInclude_range :
    LinearMap.range (cutoffInclude M K).toLinearMap =
      LinearMap.range (photonCutoff M K).toLinearMap := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨cutoffInclude M K y, photonCutoff_include M K y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨cutoffCoordinates M K y, cutoffInclude_coordinates M K y⟩

end CVQKD.Purification
