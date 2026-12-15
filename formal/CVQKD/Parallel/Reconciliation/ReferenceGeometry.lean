import CVQKD.Parallel.Reconciliation.Algebra
import CVQKD.VirtualSymmetry.Geometry

/-! Exact grouping of interleaved real and imaginary record coordinates into
consecutive real blocks of dimension eight. The grouping and blockwise maps
are real Hilbert isometries, so their Lebesgue and Gaussian transport uses no
spherical distribution or separate independent-block premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

abbrev Blocks (n : ℕ) := PiLp 2 (fun _ : Fin (n / 4) => Block)
abbrev BlockRecords (n : ℕ) := Blocks n
abbrev RawTargets (n : ℕ) := Fin (n / 4) → TargetBits

/-- Flatten by `2*mode + realImag`, then regroup by blocks of eight. -/
def blockIndexEquiv (n : ℕ) (hn : 4 ∣ n) :
    (Fin n × Fin 2) ≃ (Fin (n / 4) × Fin 8) :=
  finProdFinEquiv.trans ((finCongr (by
    have h := Nat.mod_eq_zero_of_dvd hn
    omega)).trans finProdFinEquiv.symm)

/-- Literal consecutive eight-real-coordinate blocks of the complex record. -/
def blockCoordinates (n : ℕ) (hn : 4 ∣ n) :
    Outcome n ≃ₗᵢ[ℝ] BlockRecords n :=
  (realCoordinates (Fin n)).trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((blockIndexEquiv n hn).trans
        (Equiv.sigmaEquivProd (Fin (n / 4)) (Fin 8)).symm)).trans
      (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin (n / 4)) (_ : Fin 8) => ℝ)))

/-- Exact conservation of squared norm under the actual block grouping. -/
theorem sum_block_norm_sq (n : ℕ) (hn : 4 ∣ n) (y : Outcome n) :
    ∑ b, ‖blockCoordinates n hn y b‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← PiLp.norm_sq_eq_of_L2, (blockCoordinates n hn).norm_map]

/-- The true block projection as a real linear map. -/
def blockProjection (n : ℕ) (hn : 4 ∣ n) (b : Fin (n / 4)) :
    Outcome n →ₗ[ℝ] Block :=
  (PiLp.projₗ (p := 2) (𝕜 := ℝ) (β := fun _ : Fin (n / 4) => Block) b).comp
    (blockCoordinates n hn).toLinearEquiv.toLinearMap

@[simp] theorem blockProjection_apply (n : ℕ) (hn : 4 ∣ n)
    (b : Fin (n / 4)) (y : Outcome n) :
    blockProjection n hn b y = blockCoordinates n hn y b := rfl

/-- Every actual block projection is nonzero, witnessed by an isolated e1 block. -/
theorem blockProjection_ne_zero (n : ℕ) (hn : 4 ∣ n) (b : Fin (n / 4)) :
    blockProjection n hn b ≠ 0 := by
  intro h
  have hh := LinearMap.congr_fun h
    ((blockCoordinates n hn).symm (PiLp.single 2 b defaultDirection))
  have hd : defaultDirection = 0 := by
    simpa only [blockProjection_apply, LinearIsometryEquiv.apply_symm_apply,
      PiLp.single_eq_same, LinearMap.zero_apply] using hh
  have he := congrArg norm hd
  simp at he

/-- Independent prescribed block isometries act on the original record,
with the exact complex-to-real grouping conjugated on both sides. -/
def blockDiagonalIsometry (n : ℕ) (hn : 4 ∣ n)
    (e : Fin (n / 4) → Block ≃ₗᵢ[ℝ] Block) :
    Outcome n ≃ₗᵢ[ℝ] Outcome n :=
  (blockCoordinates n hn).trans
    ((LinearIsometryEquiv.piLpCongrRight 2 e).trans (blockCoordinates n hn).symm)

@[simp] theorem blockDiagonalIsometry_block (n : ℕ) (hn : 4 ∣ n)
    (e : Fin (n / 4) → Block ≃ₗᵢ[ℝ] Block) (y : Outcome n) (b : Fin (n / 4)) :
    blockCoordinates n hn (blockDiagonalIsometry n hn e y) b =
      e b (blockCoordinates n hn y b) := by
  simp [blockDiagonalIsometry, LinearIsometryEquiv.piLpCongrRight_apply]

/-- Target bits are concatenated block by block in the manuscript's order. -/
def rawTargetIndexEquiv (n : ℕ) (hn : 4 ∣ n) :
    (Fin (n / 4) × Fin 8) ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (by
    have h := Nat.mod_eq_zero_of_dvd hn
    omega))

/-- The actual blockwise target as the exactly `2*n`-bit word consumed by
syndrome and verification functions. -/
def rawTargetEquiv (n : ℕ) (hn : 4 ∣ n) : RawTargets n ≃ (Fin (2 * n) → Bool) where
  toFun z i := z ((rawTargetIndexEquiv n hn).symm i).1
    ((rawTargetIndexEquiv n hn).symm i).2
  invFun w b i := w (rawTargetIndexEquiv n hn (b,i))
  left_inv z := by
    funext b i
    exact congrArg (fun p => z p.1 p.2) ((rawTargetIndexEquiv n hn).symm_apply_apply (b,i))
  right_inv w := by
    funext i
    exact congrArg w ((rawTargetIndexEquiv n hn).apply_symm_apply i)

@[simp] theorem rawTargetEquiv_apply_block (n : ℕ) (hn : 4 ∣ n)
    (z : RawTargets n) (b : Fin (n / 4)) (i : Fin 8) :
    rawTargetEquiv n hn z (rawTargetIndexEquiv n hn (b,i)) = z b i := by
  change z ((rawTargetIndexEquiv n hn).symm (rawTargetIndexEquiv n hn (b,i))).1
    ((rawTargetIndexEquiv n hn).symm (rawTargetIndexEquiv n hn (b,i))).2 = z b i
  rw [Equiv.symm_apply_apply]

/-- The target block encoding has the manuscript's exact cardinality. -/
theorem rawTargets_card (n : ℕ) (hn : 4 ∣ n) :
    Fintype.card (RawTargets n) = 2 ^ (2 * n) := by
  have hc : 8 * (n / 4) = 2 * n := by
    have h := Nat.mod_eq_zero_of_dvd hn
    omega
  simp only [RawTargets, TargetBits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_mul, hc]

end CVQKD.Parallel.Reconciliation
