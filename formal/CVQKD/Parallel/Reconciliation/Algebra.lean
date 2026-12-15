import CVQKD.Parallel.Reconciliation.AlgebraGram

noncomputable section

open scoped BigOperators Matrix
open Matrix WithLp

namespace CVQKD.Parallel.Reconciliation

/-- Multiplying `R_beta` by `v` is expanding `beta` in the literal frame. -/
theorem R_act_eq_frame (β v : Block) : act (R β) v = act (frame v) β := by
  ext row
  simp only [act_apply, R, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    frame, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- A homogeneous form of the exact forward identity; no unit-vector premise is hidden. -/
theorem R_alpha_act (u v : Block) : act (R (alpha u v)) v = (‖v‖ ^ 2) • u := by
  rw [R_act_eq_frame, alpha]
  change (act (frame v) ∘ₗ act (frame v)ᵀ) u = _
  rw [← Matrix.toLpLin_mul_same, frame_mul_transpose]
  simp

/-- Exact forward mapping for every unit direction and arbitrary target. -/
theorem R_alpha_act_of_unit (u v : Block) (hv : ‖v‖ = 1) :
    act (R (alpha u v)) v = u := by simp [R_alpha_act, hv]

/-- Squared norm identity for a real matrix with a scalar Gram matrix. -/
theorem act_norm_sq (M : BlockMatrix) (c : ℝ)
    (hM : Mᵀ * M = c • (1 : BlockMatrix)) (v : Block) :
    ‖act M v‖ ^ 2 = c * ‖v‖ ^ 2 := by
  have hdot : ‖act M v‖ ^ 2 =
      (ofLp v) ⬝ᵥ ((Mᵀ * M) *ᵥ ofLp v) := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec]
    simp [dotProduct, pow_two, Matrix.mulVec]
  rw [hdot, hM, EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.smul_mulVec, dotProduct, Finset.mul_sum,
    pow_two, mul_left_comm]


/-- Linearity of the literal weighted matrices in their coefficient vector. -/
theorem R_sub (β γ : Block) : R (β - γ) = R β - R γ := by
  simp [R, sub_smul, Finset.sum_sub_distrib]

/-- The second Gram identity holds for every coefficient vector, including zero. -/
theorem R_mul_transpose (β : Block) :
    R β * (R β)ᵀ = (‖β‖ ^ 2) • (1 : BlockMatrix) := by
  by_cases hβ : β = 0
  · simp [hβ, R]
  · have hc : ‖β‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
    have hleft : ((‖β‖ ^ 2)⁻¹ • (R β)ᵀ) * R β = (1 : BlockMatrix) := by
      rw [Matrix.smul_mul, R_transpose_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hright := mul_eq_one_comm.1 hleft
    calc
      R β * (R β)ᵀ = (‖β‖ ^ 2) • (R β * ((‖β‖ ^ 2)⁻¹ • (R β)ᵀ)) := by
        rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = (‖β‖ ^ 2) • (1 : BlockMatrix) := by rw [hright]

/-- The transpose acts with exactly the Euclidean coefficient norm. -/
theorem act_R_transpose_norm (β u : Block) :
    ‖act (R β)ᵀ u‖ = ‖β‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg β) (norm_nonneg u))).mp
  calc
    ‖act (R β)ᵀ u‖ ^ 2 = (‖β‖ ^ 2) * ‖u‖ ^ 2 :=
      act_norm_sq _ _ (by simpa only [Matrix.transpose_transpose] using R_mul_transpose β) u
    _ = (‖β‖ * ‖u‖) ^ 2 := by ring

/-- The announced coefficient norm is the product of the target and direction norms. -/
theorem alpha_norm_sq (u v : Block) :
    ‖alpha u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [alpha_eq_fixedTarget]
  exact act_norm_sq _ _ (fixedTarget_transpose_mul u) v

/-- The coefficients lie on the unit sphere when both inputs do. -/
theorem alpha_norm (u v : Block) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖alpha u v‖ = 1 := by
  have h := alpha_norm_sq u v
  rw [hu, hv] at h
  nlinarith [norm_nonneg (alpha u v)]

/-- Exact inverse reconstruction using the actual announced coefficients. -/
theorem reconstruct_unit (u v : Block) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    act (R (alpha u v))ᵀ u = v := by
  calc
    act (R (alpha u v))ᵀ u =
        act (R (alpha u v))ᵀ (act (R (alpha u v)) v) :=
      congrArg (act (R (alpha u v))ᵀ) (R_alpha_act_of_unit u v hv).symm
    _ = v := by
      change (act (R (alpha u v))ᵀ ∘ₗ act (R (alpha u v))) v = v
      rw [← Matrix.toLpLin_mul_same, R_transpose_mul, alpha_norm u v hu hv]
      simp

/-- A fresh target bit contributes `+1` for false and `-1` for true. -/
def target (z : TargetBits) : Block :=
  toLp 2 (fun i => (Real.sqrt 8)⁻¹ * if z i then -1 else 1)

@[simp] theorem target_norm (z : TargetBits) : ‖target z‖ = 1 := by
  have hcoord (i : Fin 8) : (target z i) ^ 2 = (1 : ℝ) / 8 := by
    change ((Real.sqrt 8)⁻¹ * if z i then -1 else 1) ^ 2 = _
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    cases z i <;> norm_num
  have h : ‖target z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hcoord]
    norm_num
  nlinarith [norm_nonneg (target z)]


/-- The literal fixed-target orthogonal map as a real linear isometry. -/
def fixedTargetLinearIsometry (z : TargetBits) : Block →ₗᵢ[ℝ] Block where
  toLinearMap := act (fixedTargetMatrix (target z))
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).mp
    simpa only [target_norm, one_pow, one_mul] using
      act_norm_sq _ _ (fixedTarget_transpose_mul (target z)) v

/-- The actual `O_z` map, with inverse given by the transpose of the literal matrix. -/
def fixedTargetIsometry (z : TargetBits) : Block ≃ₗᵢ[ℝ] Block := by
  let M := fixedTargetMatrix (target z)
  have hM : Mᵀ * M = 1 := by
    simpa only [M, target_norm, one_pow, one_smul] using fixedTarget_transpose_mul (target z)
  refine LinearIsometryEquiv.ofLinearIsometry (fixedTargetLinearIsometry z) (act Mᵀ) ?_ ?_
  · change act M ∘ₗ act Mᵀ = LinearMap.id
    rw [← Matrix.toLpLin_mul_same, mul_eq_one_comm.1 hM, Matrix.toLpLin_one]
  · change act Mᵀ ∘ₗ act M = LinearMap.id
    rw [← Matrix.toLpLin_mul_same, hM, Matrix.toLpLin_one]

@[simp] theorem fixedTargetIsometry_apply (z : TargetBits) (v : Block) :
    fixedTargetIsometry z v = act (fixedTargetMatrix (target z)) v := rfl

@[simp] theorem fixedTargetIsometry_symm_apply (z : TargetBits) (v : Block) :
    (fixedTargetIsometry z).symm v = act (fixedTargetMatrix (target z))ᵀ v := rfl

/-- The coefficient computation is precisely the fixed-target orthogonal map. -/
theorem alpha_target_eq_isometry (z : TargetBits) (v : Block) :
    alpha (target z) v = fixedTargetIsometry z v := by
  rw [fixedTargetIsometry_apply, alpha_eq_fixedTarget]

/-- The prescribed `e_1` direction on a zero block. -/
def defaultDirection : Block := EuclideanSpace.single 0 1

@[simp] theorem defaultDirection_norm : ‖defaultDirection‖ = 1 := by simp [defaultDirection]

/-- Actual normalization, with the manuscript's explicit zero-block branch. -/
def direction (y : Block) : Block :=
  if y = 0 then defaultDirection else ‖y‖⁻¹ • y

@[simp] theorem direction_zero : direction 0 = defaultDirection := by simp [direction]

@[simp] theorem direction_norm (y : Block) : ‖direction y‖ = 1 := by
  by_cases h : y = 0
  · simp [h]
  · simp [direction, h, norm_smul, norm_inv, norm_ne_zero_iff.mpr h]

/-- The direction/radius decomposition remains valid on the zero block. -/
theorem radius_smul_direction (y : Block) : ‖y‖ • direction y = y := by
  by_cases h : y = 0
  · simp [h]
  · simp [direction, h, smul_smul, norm_ne_zero_iff.mpr h]

/-- Bob's actual exact coefficient vector. -/
def blockAlpha (z : TargetBits) (y : Block) : Block := alpha (target z) (direction y)

@[simp] theorem blockAlpha_norm (z : TargetBits) (y : Block) : ‖blockAlpha z y‖ = 1 :=
  alpha_norm _ _ (target_norm z) (direction_norm y)

/-- Exact direction reconstruction, including the prescribed zero-block branch. -/
theorem reconstruct_direction (z : TargetBits) (y : Block) :
    act (R (blockAlpha z y))ᵀ (target z) = direction y :=
  reconstruct_unit _ _ (target_norm z) (direction_norm y)

/-- Exact block reconstruction, with no exclusion of zero inputs. -/
theorem reconstruct_block (z : TargetBits) (y : Block) :
    ‖y‖ • act (R (blockAlpha z y))ᵀ (target z) = y := by
  rw [reconstruct_direction, radius_smul_direction]


/- Actual axiom closure for each completed statement in this module. -/
#print axioms R_act_eq_frame
#print axioms R_alpha_act
#print axioms R_alpha_act_of_unit
#print axioms act_norm_sq
#print axioms R_sub
#print axioms R_mul_transpose
#print axioms act_R_transpose_norm
#print axioms alpha_norm_sq
#print axioms alpha_norm
#print axioms reconstruct_unit
#print axioms target_norm
#print axioms fixedTargetIsometry_apply
#print axioms fixedTargetIsometry_symm_apply
#print axioms alpha_target_eq_isometry
#print axioms defaultDirection_norm
#print axioms direction_zero
#print axioms direction_norm
#print axioms radius_smul_direction
#print axioms blockAlpha_norm
#print axioms reconstruct_direction
#print axioms reconstruct_block
#print axioms fixedTargetLinearIsometry
#print axioms fixedTargetIsometry

end CVQKD.Parallel.Reconciliation
