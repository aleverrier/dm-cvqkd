import CVQKD.Heterodyne.Covariance
import CVQKD.Purification.EveAction
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import CVQKD.TraceClass.Separable

/-! Actual optical ket insertion and retained-Eve bra in completed occupation
coordinates. The maps act on the entire Hilbert tensor representation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Topology Classical
open Filter TopologicalSpace
namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry

variable {M E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem eveProduct_norm (x : Space M) (e : E) : ‖eveProduct x e‖ = ‖x‖ * ‖e‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), eveProduct_inner,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  norm_cast
  ring

/-- Insertion of the actual optical/Fock vector, with arbitrary retained Eve. -/
def eveKet (x : Space M) : E →L[ℂ] EveSpace (Occupation M) E :=
  (eveProductBilinear x).mkContinuous ‖x‖ (fun e => by
    exact (eveProduct_norm x e).le)

omit [CompleteSpace E] in
@[simp] theorem eveKet_apply (x : Space M) (e : E) : eveKet x e = eveProduct x e := rfl

/-- The literal retained-Eve bra. -/
def eveBra (x : Space M) : EveSpace (Occupation M) E →L[ℂ] E := (eveKet x).adjoint

omit [CompleteSpace E] in
theorem eveKet_norm_le (x : Space M) : ‖eveKet (E := E) x‖ ≤ ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem eveBra_norm_le (x : Space M) : ‖eveBra (E := E) x‖ ≤ ‖x‖ := by
  rw [eveBra, ContinuousLinearMap.adjoint.norm_map]
  exact eveKet_norm_le x

/-- For a normalized input vector, ket insertion is an isometry. -/
def eveKetIsometry (x : Space M) (hx : ‖x‖ = 1) : E →ₗᵢ[ℂ] EveSpace (Occupation M) E where
  toLinearMap := eveProductBilinear x
  norm_map' e := by
    change ‖eveProduct x e‖ = ‖e‖
    simpa [hx] using eveProduct_norm x e

omit [CompleteSpace E] in
@[simp] theorem eveKetIsometry_toContinuousLinearMap (x : Space M) (hx : ‖x‖ = 1) :
    (eveKetIsometry (E := E) x hx).toContinuousLinearMap = eveKet x := by ext e; rfl

/-- Exact bra action on a product vector. -/
theorem eveBra_product (x y : Space M) (e : E) :
    eveBra x (eveProduct y e) = inner ℂ x y • e := by
  apply ext_inner_left ℂ
  intro f
  rw [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply, eveProduct_inner,
    inner_smul_right]

@[simp] theorem eveBra_single (x : Space M) (d : Occupation M) (e : E) :
    eveBra x (lp.single 2 d e) = conj (x d) • e := by
  rw [← eveProduct_single d e, eveBra_product]
  simp only [lp.inner_single_right, RCLike.inner_apply, one_mul]

/-- Full physical covariance before any photon cutoff or measurement. -/
theorem eveBra_covariance (n : ℕ) (U : ModeUnitary n) (x : Space (ABModes n)) :
    (eveBra (E := E) (abAction n U x)).comp (eveABAction n U).toLinearIsometry.toContinuousLinearMap =
      eveBra x := by
  ext v : 1
  apply ext_inner_left ℂ
  intro e
  rw [ContinuousLinearMap.comp_apply, eveBra, ContinuousLinearMap.adjoint_inner_right,
    eveKet_apply, eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  rw [← eveABAction_product]
  exact (eveABAction (E := E) n U).inner_map_map _ _

/-- The recorded optical bra transforms by the same U on X and Y. -/
theorem eveBra_record_covariance (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) :
    (eveBra (E := E) (opticalCoherent
      (recordAmplitude n (outcomeAction n U x) (outcomeAction n U y)))).comp
        (eveABAction n U).toLinearIsometry.toContinuousLinearMap =
      eveBra (opticalCoherent (recordAmplitude n x y)) := by
  rw [← abAction_opticalCoherent]
  exact eveBra_covariance n U _

/-- Ket insertion is linear in the Fock vector, as a bounded-operator-valued map. -/
def eveKetLinear : Space M →ₗ[ℂ] (E →L[ℂ] EveSpace (Occupation M) E) where
  toFun := eveKet
  map_add' x y := by ext e d; simp [eveKet_apply, add_smul]
  map_smul' c x := by ext e d; simp [eveKet_apply, smul_smul]

def eveKetCLM : Space M →L[ℂ] (E →L[ℂ] EveSpace (Occupation M) E) :=
  LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ)
    (E := Space M) (F := E →L[ℂ] EveSpace (Occupation M) E)
    (σ := RingHom.id ℂ) (eveKetLinear (M := M) (E := E)) 1
    (fun x : Space M => by
      change ‖eveKet (E := E) x‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using eveKet_norm_le (E := E) x)

omit [CompleteSpace E] in
@[simp] theorem eveKetCLM_apply (x : Space M) : eveKetCLM (E := E) x = eveKet x := rfl

omit [CompleteSpace E] in
theorem continuous_eveKet : Continuous (eveKet (M := M) (E := E)) :=
  (eveKetCLM (M := M) (E := E)).continuous

theorem continuous_eveBra : Continuous (eveBra (M := M) (E := E)) :=
  ContinuousLinearMap.adjoint.continuous.comp continuous_eveKet

/-- A scalar Eve coordinate of an arbitrary completed tensor vector. -/
def eveCoordinate (e : E) (ψ : EveSpace (Occupation M) E) : Space M := by
  refine ⟨fun d => inner ℂ e (ψ d), memℓp_gen ?_⟩
  have hs : Summable (fun d => ‖ψ d‖ ^ 2) := by
    simpa using (lp.memℓp ψ).summable (by norm_num)
  have hd (d : Occupation M) : ‖inner ℂ e (ψ d)‖ ^ 2 ≤ ‖e‖ ^ 2 * ‖ψ d‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) e (ψ d)) 2
  simpa using (hs.mul_left (‖e‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hd

omit [CompleteSpace E] in
@[simp] theorem eveCoordinate_apply (e : E) (ψ : EveSpace (Occupation M) E) (d : Occupation M) :
    eveCoordinate e ψ d = inner ℂ e (ψ d) := rfl

/-- The retained bra has the actual scalar optical overlap in every Eve coordinate. -/
theorem inner_eveBra (x : Space M) (e : E) (ψ : EveSpace (Occupation M) E) :
    inner ℂ e (eveBra x ψ) = inner ℂ x (eveCoordinate e ψ) := by
  rw [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro d
  simp only [eveProduct_apply, inner_smul_left, eveCoordinate_apply, RCLike.inner_apply]
  ring

omit [CompleteSpace E] in
/-- Compatibility name for the general separable-Hilbert coordinate theorem. -/
theorem hilbertBasis_countable [SeparableSpace E] {κ : Type*} (b : HilbertBasis κ ℂ E) :
    Countable κ := CVQKD.TraceClass.hilbertBasis_countable b

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
/-- Exact nonnegative-coordinate Parseval identity in the completed occupation tensor. -/
theorem lp_norm_sq_ofReal {ι : Type*} (ψ : lp (fun _ : ι => E) 2) :
    ENNReal.ofReal (‖ψ‖ ^ 2) = ∑' d, ENNReal.ofReal (‖ψ d‖ ^ 2) := by
  have hn : ‖ψ‖ ^ 2 = ∑' d, ‖ψ d‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
  have hs : Summable (fun d => ‖ψ d‖ ^ 2) := by
    simpa using (lp.memℓp ψ).summable (by norm_num)
  rw [hn, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]

omit [CompleteSpace E] in
theorem hilbertBasis_norm_sq_ofReal {κ : Type*} (b : HilbertBasis κ ℂ E) (e : E) :
    ENNReal.ofReal (‖e‖ ^ 2) = ∑' k, ENNReal.ofReal (‖inner ℂ (b k) e‖ ^ 2) := by
  have h := lp_norm_sq_ofReal (b.repr e)
  simpa only [b.repr.norm_map, b.repr_apply_apply] using h

omit [CompleteSpace E] in
/-- Summing the squared scalar Eve-coordinate norms exactly recovers the tensor norm. -/
theorem eveCoordinate_tsum_norm_sq {κ : Type*} (b : HilbertBasis κ ℂ E)
    (ψ : EveSpace (Occupation M) E) :
    ∑' k, ENNReal.ofReal (‖eveCoordinate (b k) ψ‖ ^ 2) = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  simp_rw [lp_norm_sq_ofReal, eveCoordinate_apply]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro d
  exact (hilbertBasis_norm_sq_ofReal b (ψ d)).symm

end CVQKD.Heterodyne
