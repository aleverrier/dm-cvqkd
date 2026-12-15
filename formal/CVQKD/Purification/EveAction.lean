import CVQKD.Purification.EveTensor
import CVQKD.Purification.ABAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A physical unitary tensor identity, extended from the dense algebraic tensor. -/
def eveUnitary (V : lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2) :
    EveSpace ι E ≃ₗᵢ[ℂ] EveSpace ι E :=
  let T := TensorProduct.congrIsometry V (LinearIsometryEquiv.refl ℂ E)
  T.toLinearEquiv.extendOfIsometry eveTensorLinear eveTensorLinear
    eveTensor_denseRange eveTensor_denseRange (fun x => by
      change ‖eveTensorIsometry (T x)‖ = ‖eveTensorIsometry x‖
      simp)

theorem eveUnitary_product
    (V : lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2)
    (x : lp (fun _ : ι => ℂ) 2) (e : E) :
    eveUnitary V (eveProduct x e) = eveProduct (V x) e := by
  change eveUnitary V (eveTensorLinear (x ⊗ₜ[ℂ] e)) = _
  rw [eveUnitary, LinearEquiv.extendOfIsometry_eq]
  rfl

def eveABAction (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) :
    EveSpace (Occupation (ABModes n)) E ≃ₗᵢ[ℂ] EveSpace (Occupation (ABModes n)) E :=
  eveUnitary (abAction n U)

theorem eveABAction_product (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n)
    (x : Space (ABModes n)) (e : E) :
    eveABAction n U (eveProduct x e) = eveProduct (abAction n U x) e :=
  eveUnitary_product _ x e

end CVQKD.Purification
