import CVQKD.Fock.Tensor
import Mathlib.Analysis.Normed.Operator.Extend

/-! The completed Fock tensor an arbitrary Hilbert space, realized by
Hilbert-valued square-summable occupation coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev EveSpace (ι E : Type*) [NormedAddCommGroup E] := lp (fun _ : ι => E) 2

def eveProduct (x : lp (fun _ : ι => ℂ) 2) (e : E) : EveSpace ι E := by
  refine ⟨fun i => x i • e, memℓp_gen ?_⟩
  have hx : Summable (fun i => ‖x i‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num)
  simpa [norm_smul, mul_pow] using hx.mul_right (‖e‖ ^ 2)

omit [CompleteSpace E] in
@[simp] theorem eveProduct_apply (x : lp (fun _ : ι => ℂ) 2) (e : E) (i : ι) :
    eveProduct x e i = x i • e := rfl

omit [CompleteSpace E] in
theorem eveProduct_inner (x y : lp (fun _ : ι => ℂ) 2) (e f : E) :
    inner ℂ (eveProduct x e) (eveProduct y f) = inner ℂ x y * inner ℂ e f := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum x y, ← tsum_mul_right]
  apply tsum_congr
  intro i
  simp only [eveProduct_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

def eveProductBilinear : lp (fun _ : ι => ℂ) 2 →ₗ[ℂ] E →ₗ[ℂ] EveSpace ι E where
  toFun x :=
    { toFun := eveProduct x
      map_add' e f := by apply lp.ext; funext i; simp [smul_add]
      map_smul' c e := by apply lp.ext; funext i; simp [smul_smul, mul_comm] }
  map_add' x y := by ext e i; simp [add_smul]
  map_smul' c x := by ext e i; simp [smul_smul]

def eveTensorLinear : (lp (fun _ : ι => ℂ) 2 ⊗[ℂ] E) →ₗ[ℂ] EveSpace ι E :=
  TensorProduct.lift eveProductBilinear

omit [CompleteSpace E] in
@[simp] theorem eveTensorLinear_tmul (x : lp (fun _ : ι => ℂ) 2) (e : E) :
    eveTensorLinear (x ⊗ₜ[ℂ] e) = eveProduct x e := rfl

omit [CompleteSpace E] in
theorem eveTensorLinear_inner (x y : lp (fun _ : ι => ℂ) 2 ⊗[ℂ] E) :
    inner ℂ (eveTensorLinear x) (eveTensorLinear y) = inner ℂ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x e =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul y f => simp [eveProduct_inner]
    | add y z hy hz => simp only [map_add, inner_add_right, hy, hz]
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz]

def eveTensorIsometry : (lp (fun _ : ι => ℂ) 2 ⊗[ℂ] E) →ₗᵢ[ℂ] EveSpace ι E :=
  eveTensorLinear.isometryOfInner eveTensorLinear_inner

omit [CompleteSpace E] in
theorem eveProduct_single [DecidableEq ι] (i : ι) (e : E) :
    eveProduct (lp.single 2 i (1 : ℂ)) e = lp.single 2 i e := by
  apply lp.ext
  funext j
  simp only [eveProduct_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

omit [CompleteSpace E] in
/-- The algebraic tensor embeds densely and isometrically into this complete
Hilbert space, so it is a faithful completed tensor realization. -/
theorem eveTensor_denseRange : DenseRange (eveTensorLinear (ι := ι) (E := E)) := by
  classical
  change Dense (LinearMap.range (eveTensorLinear (ι := ι) (E := E)) : Set (EveSpace ι E))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  intro x _
  refine mem_closure_of_tendsto (lp.hasSum_single (show (2 : ENNReal) ≠ ⊤ by norm_num) x)
    (Filter.Eventually.of_forall ?_)
  intro s
  exact Submodule.sum_mem _ (fun i _ => ⟨lp.single 2 i (1 : ℂ) ⊗ₜ[ℂ] x i,
    (eveTensorLinear_tmul _ _).trans (eveProduct_single i (x i))⟩)

end CVQKD.Purification
