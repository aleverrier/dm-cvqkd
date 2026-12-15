import CVQKD.Purification.OccupationCutoff

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant Matrix
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

def cutoffCoordinatesLinear : Space M →ₗ[ℂ] EuclideanSpace ℂ (CutoffIndex M K) where
  toFun := cutoffCoordinates M K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cutoffActionLinear (U : Matrix.unitaryGroup M ℂ) :
    EuclideanSpace ℂ (CutoffIndex M K) →ₗ[ℂ] EuclideanSpace ℂ (CutoffIndex M K) :=
  (cutoffCoordinatesLinear M K).comp
    ((secondQuantization U).toLinearMap.comp (cutoffInclude M K).toLinearMap)

theorem cutoffAction_intertwines (U : Matrix.unitaryGroup M ℂ)
    (x : EuclideanSpace ℂ (CutoffIndex M K)) :
    cutoffInclude M K (cutoffActionLinear M K U x) =
      secondQuantization U (cutoffInclude M K x) := by
  change cutoffInclude M K (cutoffCoordinates M K
    (secondQuantization U (cutoffInclude M K x))) = _
  rw [cutoffInclude_coordinates]
  have h := congrArg (fun T : Space M →L[ℂ] Space M => T (cutoffInclude M K x))
    (secondQuantization_commutes_degreeProjection U (fun q => q ≤ K))
  change secondQuantization U (photonCutoff M K (cutoffInclude M K x)) =
    photonCutoff M K (secondQuantization U (cutoffInclude M K x)) at h
  rw [photonCutoff_include] at h
  exact h.symm

theorem cutoffAction_one : cutoffActionLinear M K 1 = LinearMap.id := by
  ext x : 1
  apply (cutoffInclude M K).injective
  rw [cutoffAction_intertwines, secondQuantization_one]
  rfl

theorem cutoffAction_mul (U V : Matrix.unitaryGroup M ℂ) :
    cutoffActionLinear M K (U * V) =
      (cutoffActionLinear M K U).comp (cutoffActionLinear M K V) := by
  ext x : 1
  apply (cutoffInclude M K).injective
  simp only [LinearMap.comp_apply, cutoffAction_intertwines, secondQuantization_mul,
    ContinuousLinearMap.comp_apply]

def cutoffActionEquiv (U : Matrix.unitaryGroup M ℂ) :
    EuclideanSpace ℂ (CutoffIndex M K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CutoffIndex M K) where
  toLinearEquiv :=
    { cutoffActionLinear M K U with
      invFun := cutoffActionLinear M K U⁻¹
      left_inv := fun x => by
        change cutoffActionLinear M K U⁻¹ (cutoffActionLinear M K U x) = x
        have h := congrArg (fun L => L x) (cutoffAction_mul M K U⁻¹ U).symm
        simpa only [inv_mul_cancel, cutoffAction_one, LinearMap.id_apply,
          LinearMap.comp_apply] using h
      right_inv := fun x => by
        change cutoffActionLinear M K U (cutoffActionLinear M K U⁻¹ x) = x
        have h := congrArg (fun L => L x) (cutoffAction_mul M K U U⁻¹).symm
        simpa only [mul_inv_cancel, cutoffAction_one, LinearMap.id_apply,
          LinearMap.comp_apply] using h }
  norm_map' := fun x => by
    change ‖cutoffActionLinear M K U x‖ = ‖x‖
    rw [← (cutoffInclude M K).norm_map, cutoffAction_intertwines]
    change ‖secondQuantizationEquiv U (cutoffInclude M K x)‖ = ‖x‖
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

def cutoffUnitary (U : Matrix.unitaryGroup M ℂ) : Matrix.unitaryGroup (CutoffIndex M K) ℂ :=
  ⟨LinearMap.toMatrix (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis
      (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis (cutoffActionLinear M K U),
    (cutoffActionEquiv M K U).toMatrix_mem_unitaryGroup
      (EuclideanSpace.basisFun (CutoffIndex M K) ℂ)
      (EuclideanSpace.basisFun (CutoffIndex M K) ℂ)⟩

theorem cutoffInclude_basis (a : CutoffIndex M K) :
    cutoffInclude M K (EuclideanSpace.basisFun (CutoffIndex M K) ℂ a) =
      occupationKet a.val := by
  rw [cutoffInclude_eq_sum]
  simp [EuclideanSpace.basisFun_apply]

theorem cutoffUnitary_apply (U : Matrix.unitaryGroup M ℂ) (a b : CutoffIndex M K) :
    cutoffUnitary M K U a b = secondQuantization U (occupationKet b.val) a.val := by
  simp only [cutoffUnitary, LinearMap.toMatrix_apply]
  change secondQuantization U (cutoffInclude M K
    (EuclideanSpace.basisFun (CutoffIndex M K) ℂ b)) a.val = _
  rw [cutoffInclude_basis]

theorem cutoffUnitary_mulVec (U : Matrix.unitaryGroup M ℂ)
    (x : EuclideanSpace ℂ (CutoffIndex M K)) :
    (cutoffUnitary M K U).val *ᵥ (x : CutoffIndex M K → ℂ) =
      (cutoffActionLinear M K U x : CutoffIndex M K → ℂ) := by
  convert! LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis
    (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis
    (cutoffActionLinear M K U) x using 1

def cutoffRepresentation : Matrix.unitaryGroup M ℂ →* Matrix.unitaryGroup (CutoffIndex M K) ℂ where
  toFun := cutoffUnitary M K
  map_one' := by
    apply Subtype.ext
    change LinearMap.toMatrix _ _ (cutoffActionLinear M K 1) = 1
    rw [cutoffAction_one, LinearMap.toMatrix_id]
  map_mul' U V := by
    apply Subtype.ext
    change LinearMap.toMatrix _ _ (cutoffActionLinear M K (U * V)) = _
    rw [cutoffAction_mul, LinearMap.toMatrix_comp _
      (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis]
    rfl

theorem secondQuantization_cutoff_ket (U : Matrix.unitaryGroup M ℂ) (b : CutoffIndex M K) :
    secondQuantization U (occupationKet b.val) =
      ∑ a : CutoffIndex M K, cutoffUnitary M K U a b • occupationKet a.val := by
  have h := cutoffAction_intertwines M K U (EuclideanSpace.basisFun (CutoffIndex M K) ℂ b)
  rw [cutoffInclude_basis] at h
  rw [← h, cutoffInclude_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  change secondQuantization U (cutoffInclude M K
    (EuclideanSpace.basisFun (CutoffIndex M K) ℂ b)) a.val = _
  rw [cutoffInclude_basis, cutoffUnitary_apply]

theorem continuous_cutoffRepresentation : Continuous (cutoffRepresentation M K) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  change Continuous (fun U : Matrix.unitaryGroup M ℂ => cutoffUnitary M K U a b)
  simp_rw [cutoffUnitary_apply]
  exact ((lp.evalCLM ℂ (fun _ : Occupation M => ℂ) 2 a.val).continuous).comp
    (continuous_secondQuantization_ket b.val)

end CVQKD.Purification
