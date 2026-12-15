import CVQKD.TraceClass.Blocks
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators TensorProduct ComplexConjugate
namespace CVQKD.TraceClass
variable {I F : Type*} [Fintype I]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def finiteProduct (x : EuclideanSpace ℂ I) (f : F) : Blocks I F :=
  WithLp.toLp 2 (fun i => x i • f)

omit [Fintype I] [CompleteSpace F] in
@[simp] theorem finiteProduct_apply (x : EuclideanSpace ℂ I) (f : F) (i : I) :
    finiteProduct x f i = x i • f := rfl

def finiteTensorLinear : (EuclideanSpace ℂ I ⊗[ℂ] F) →ₗ[ℂ] Blocks I F :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := finiteProduct x
          map_add' := fun f g => by ext i; simp [smul_add]
          map_smul' := fun c f => by ext i; simp [smul_smul, mul_comm] }
      map_add' := fun x y => by ext f i; simp [add_smul]
      map_smul' := fun c x => by ext f i; simp [smul_smul] }

omit [Fintype I] [CompleteSpace F] in
@[simp] theorem finiteTensorLinear_tmul (x : EuclideanSpace ℂ I) (f : F) :
    finiteTensorLinear (x ⊗ₜ[ℂ] f) = finiteProduct x f := rfl

omit [CompleteSpace F] in
theorem finiteProduct_inner (x y : EuclideanSpace ℂ I) (f g : F) :
    inner ℂ (finiteProduct x f) (finiteProduct y g) = inner ℂ x y * inner ℂ f g := by
  simp only [PiLp.inner_apply, finiteProduct_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [CompleteSpace F] in
theorem finiteTensorLinear_inner (x y : EuclideanSpace ℂ I ⊗[ℂ] F) :
    inner ℂ (finiteTensorLinear x) (finiteTensorLinear y) = inner ℂ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x f =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul y g => simp [finiteProduct_inner]
    | add y z hy hz => simp only [map_add, inner_add_right, hy, hz]
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz]

def finiteTensorIsometry : (EuclideanSpace ℂ I ⊗[ℂ] F) →ₗᵢ[ℂ] Blocks I F :=
  finiteTensorLinear.isometryOfInner finiteTensorLinear_inner

theorem finiteProduct_basis (i : I) (f : F) :
    finiteProduct (EuclideanSpace.basisFun I ℂ i) f = insert i f := by
  classical
  ext j
  simp [EuclideanSpace.basisFun_apply, insert_apply, eq_comm]

/-- The finite register tensor arbitrary F is already complete: this map is
onto the complete Hilbert direct sum, without any rank bound on F. -/
def finiteTensorEquiv : (EuclideanSpace ℂ I ⊗[ℂ] F) ≃ₗᵢ[ℂ] Blocks I F :=
  LinearIsometryEquiv.ofSurjective finiteTensorIsometry (fun v => by
    refine ⟨∑ i, EuclideanSpace.basisFun I ℂ i ⊗ₜ[ℂ] v i, ?_⟩
    change finiteTensorLinear (∑ i, EuclideanSpace.basisFun I ℂ i ⊗ₜ[ℂ] v i) = v
    simp only [map_sum, finiteTensorLinear_tmul, finiteProduct_basis, sum_insert_coord])

/-- Explicit output ordering E tensor J, with e tensor |j> sent to its j block. -/
def outputTensorEquiv : (F ⊗[ℂ] EuclideanSpace ℂ I) ≃ₗᵢ[ℂ] Blocks I F :=
  (TensorProduct.commIsometry ℂ F (EuclideanSpace ℂ I)).trans finiteTensorEquiv

theorem outputTensorEquiv_tmul (f : F) (x : EuclideanSpace ℂ I) :
    outputTensorEquiv (f ⊗ₜ[ℂ] x) = finiteProduct x f := rfl

theorem outputTensorEquiv_basis (f : F) (i : I) :
    outputTensorEquiv (f ⊗ₜ[ℂ] EuclideanSpace.basisFun I ℂ i) = insert i f :=
  finiteProduct_basis i f

end CVQKD.TraceClass
