import CVQKD.Discrete.InverseColumns
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Exact compression of the full inverse to an arbitrary number cutoff.
The inverse is only specified on the range of the number embedding. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

open ContinuousLinearMap

abbrev Levels (m : ℕ) := EuclideanSpace ℂ (Fin m)

def unitLevel {m : ℕ} (j : Fin m) : Levels m := EuclideanSpace.single j 1

theorem levels_ext {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A B : Levels m →L[ℂ] H} (h : ∀ j, A (unitLevel j) = B (unitLevel j)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr x]
  unfold unitLevel at h
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, h]

def modeColumns {m : ℕ} (v : Fin m → Mode) : Levels m →L[ℂ] Mode :=
  ∑ j : Fin m, rankOne ℂ (v j) (unitLevel j)

theorem modeColumns_unit {m : ℕ} (v : Fin m → Mode) (j : Fin m) :
    modeColumns v (unitLevel j) = v j := by
  simp [modeColumns, rankOne_apply, unitLevel,
    EuclideanSpace.inner_single_left, ite_smul]

def numberEmbed (m : ℕ) : Levels m →L[ℂ] Mode :=
  modeColumns (fun j => oneModeBasis j.val)

def numberExtract (m : ℕ) : Mode →L[ℂ] Levels m := adjoint (numberEmbed m)

theorem numberEmbed_unit {m : ℕ} (j : Fin m) :
    numberEmbed m (unitLevel j) = oneModeBasis j.val := modeColumns_unit _ j

theorem numberExtract_apply {m : ℕ} (v : Mode) (i : Fin m) :
    numberExtract m v i = inner ℂ (oneModeBasis i.val) v := by
  rw [← numberEmbed_unit i, ← adjoint_inner_right, ← numberExtract]
  simp only [unitLevel, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem numberExtract_embed (m : ℕ) :
    (numberExtract m).comp (numberEmbed m) = ContinuousLinearMap.id ℂ (Levels m) := by
  apply levels_ext
  intro j
  apply PiLp.ext
  intro i
  rw [comp_apply, numberEmbed_unit, numberExtract_apply, oneModeBasis_inner, id_apply]
  simp [unitLevel, Fin.val_inj]

def inverseLift (m : ℕ) (d : ℝ) (w : ℂ) (g : ℝ) : Levels m →L[ℂ] Mode :=
  modeColumns (fun j => inverseKet d w g j.val)

theorem tiltEffect_inverseLift (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (tiltEffect d w g).comp (inverseLift m d w g) = numberEmbed m := by
  apply levels_ext
  intro j
  rw [comp_apply, inverseLift, modeColumns_unit, tiltEffect_inverseKet hd, numberEmbed_unit]

/-- Every input in the cutoff has a unique preimage in the full optical space. -/
theorem inverseLift_iff {m : ℕ} {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ)
    (x : Levels m) (v : Mode) :
    tiltEffect d w g v = numberEmbed m x ↔ v = inverseLift m d w g x := by
  rw [← tiltEffect_inverseLift m hd g, comp_apply, (tiltEffect_injective hd g).eq_iff]

def levelMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : Levels m →L[ℂ] Levels m :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin m) M

theorem levelMatrix_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (x : Levels m) (i : Fin m) :
    levelMatrix M x i = ∑ j : Fin m, M i j * x j := rfl

theorem levelMatrix_unit {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    levelMatrix M (unitLevel j) i = M i j := by
  simp [levelMatrix_apply, unitLevel]

theorem levelMatrix_adjoint_unit {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (j k : Fin m) :
    adjoint (levelMatrix M) (unitLevel j) k = conj (M j k) := by
  have he := adjoint_inner_right (levelMatrix M) (unitLevel k) (unitLevel j)
  simp only [unitLevel, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul] at he
  exact he.trans (congrArg (conj : ℂ → ℂ) (levelMatrix_unit M j k))

/-- The jth column has diagonal weight d^((j+1)/2) times the coefficients of
exp(-w b†) applied to the jth number ket. -/
def inverseFactor (m : ℕ) (d : ℝ) (w : ℂ) : Levels m →L[ℂ] Levels m :=
  levelMatrix (fun i j => factorEntry d w i.val j.val)

theorem inverseFactor_unit {m : ℕ} (d : ℝ) (w : ℂ) (i j : Fin m) :
    inverseFactor m d w (unitLevel j) i =
      (if j.val ≤ i.val then (rootFac i.val : ℂ) / rootFac j.val *
        ((-w) ^ (i.val - j.val) / (i.val - j.val).factorial) else 0) *
          (Real.sqrt d : ℂ) ^ (j.val + 1) := by
  rw [inverseFactor, levelMatrix_unit]
  rfl

theorem inverseLift_compression (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (numberExtract m).comp (inverseLift m d w g) =
      (Real.exp g : ℂ) • (inverseFactor m d w).comp (adjoint (inverseFactor m d w)) := by
  apply levels_ext
  intro j
  apply PiLp.ext
  intro i
  simp only [comp_apply, inverseLift, modeColumns_unit, numberExtract_apply, inner_inverseKet hd,
    _root_.smul_apply, PiLp.smul_apply, smul_eq_mul, inverseFactor,
    levelMatrix_apply, levelMatrix_adjoint_unit]

/-- Inverse compression stated without introducing a globally defined inverse.
The solution is unique already from the full-space equation. -/
theorem displaced_inverse_compression (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    ∃! X : Levels m →L[ℂ] Mode, (tiltEffect d w g).comp X = adjoint (numberExtract m) ∧
      (numberExtract m).comp X =
        (Real.exp g : ℂ) • (inverseFactor m d w).comp (adjoint (inverseFactor m d w)) := by
  have he : adjoint (numberExtract m) = numberEmbed m := adjoint_adjoint _
  rw [he]
  refine ⟨inverseLift m d w g, ⟨tiltEffect_inverseLift m hd g,
    inverseLift_compression m hd g⟩, ?_⟩
  intro X hX
  apply ContinuousLinearMap.ext
  intro x
  exact (inverseLift_iff hd g x (X x)).mp (DFunLike.congr_fun hX.1 x)

end CVQKD.Discrete
