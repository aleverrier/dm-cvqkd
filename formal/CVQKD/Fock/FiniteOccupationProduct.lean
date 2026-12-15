import CVQKD.Fock.Tensor
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite products in completed occupation-coordinate Hilbert spaces.
Only finite families of the existing scalar `lp` spaces are used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Fock
variable {I : Type*}

def finiteTupleSplit (n : ℕ) : (Fin (n + 1) → I) ≃ I × (Fin n → I) where
  toFun k := (k 0, fun i => k i.succ)
  invFun k := Fin.cons k.1 k.2
  left_inv k := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv k := by rcases k with ⟨a,k⟩; rfl

theorem finiteProduct_hasSum_nonneg (n : ℕ) (f : Fin n → I → ℝ) (s : Fin n → ℝ)
    (hp : ∀ i k, 0 ≤ f i k) (hs : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun k : Fin n → I => ∏ i, f i (k i)) (∏ i, s i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => s i.succ)
      (fun i => hp i.succ) (fun i => hs i.succ)
    have hs₀ : Summable (f 0) := (hs 0).summable
    have hst : Summable (fun k : Fin n → I => ∏ i : Fin n, f i.succ (k i)) := ht.summable
    have hsm : Summable (fun q : I × (Fin n → I) => f 0 q.1 *
        ∏ i : Fin n, f i.succ (q.2 i)) :=
      Summable.mul_of_nonneg (f := f 0)
        (g := fun k : Fin n → I => ∏ i : Fin n, f i.succ (k i)) hs₀ hst
        (hp 0) (fun k => Finset.prod_nonneg fun i _ => hp i.succ (k i))
    have hm := HasSum.mul (f := f 0) (g := fun k : Fin n → I => ∏ i : Fin n, f i.succ (k i))
      (hs 0) ht hsm
    have he := (finiteTupleSplit n).hasSum_iff.mpr hm
    simpa only [Fin.prod_univ_succ, finiteTupleSplit, Equiv.coe_fn_mk, Function.comp_def] using he

theorem finiteProduct_hasSum_complex (n : ℕ) (f : Fin n → I → ℂ) (s : Fin n → ℂ)
    (hs : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun k : Fin n → I => ∏ i, f i (k i)) (∏ i, s i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => s i.succ) (fun i => hs i.succ)
    have hs₀ : Summable (fun k => ‖f 0 k‖) := (hs 0).summable.norm
    have hst : Summable (fun k : Fin n → I => ‖∏ i : Fin n, f i.succ (k i)‖) := ht.summable.norm
    have hsm : Summable (fun q : I × (Fin n → I) => f 0 q.1 *
        ∏ i : Fin n, f i.succ (q.2 i)) :=
      summable_mul_of_summable_norm (f := f 0)
        (g := fun k : Fin n → I => ∏ i : Fin n, f i.succ (k i)) hs₀ hst
    have hm := HasSum.mul (f := f 0) (g := fun k : Fin n → I => ∏ i : Fin n, f i.succ (k i))
      (hs 0) ht hsm
    have he := (finiteTupleSplit n).hasSum_iff.mpr hm
    simpa only [Fin.prod_univ_succ, finiteTupleSplit, Equiv.coe_fn_mk, Function.comp_def] using he

def finiteOccupationProduct (n : ℕ) (v : Fin n → lp (fun _ : I => ℂ) 2) :
    lp (fun _ : Fin n → I => ℂ) 2 := by
  refine ⟨fun k => ∏ i, v i (k i), memℓp_gen ?_⟩
  have hs (i : Fin n) : Summable (fun k => ‖v i k‖ ^ 2) := by
    simpa using (lp.memℓp (v i)).summable (by norm_num)
  have h := finiteProduct_hasSum_nonneg n (fun i k => ‖v i k‖ ^ 2)
    (fun i => ∑' k, ‖v i k‖ ^ 2) (fun _ _ => sq_nonneg _) (fun i => (hs i).hasSum)
  simpa only [norm_prod, Finset.prod_pow, ENNReal.toReal_ofNat, Real.rpow_two] using h.summable

@[simp] theorem finiteOccupationProduct_apply (n : ℕ) (v : Fin n → lp (fun _ : I => ℂ) 2)
    (k : Fin n → I) : finiteOccupationProduct n v k = ∏ i, v i (k i) := rfl

theorem finiteOccupationProduct_inner (n : ℕ) (v w : Fin n → lp (fun _ : I => ℂ) 2) :
    inner ℂ (finiteOccupationProduct n v) (finiteOccupationProduct n w) =
      ∏ i, inner ℂ (v i) (w i) := by
  have h := finiteProduct_hasSum_complex n (fun i k => inner ℂ (v i k) (w i k))
    (fun i => inner ℂ (v i) (w i)) (fun i => by
      rw [lp.inner_eq_tsum]
      exact (lp.summable_inner (𝕜 := ℂ) (v i) (w i)).hasSum)
  rw [lp.inner_eq_tsum]
  convert h.tsum_eq using 1
  apply tsum_congr
  intro k
  simp only [finiteOccupationProduct_apply, RCLike.inner_apply', map_prod,
    Finset.prod_mul_distrib]

theorem finiteOccupationProduct_norm_sq (n : ℕ) (v : Fin n → lp (fun _ : I => ℂ) 2) :
    ‖finiteOccupationProduct n v‖ ^ 2 = ∏ i, ‖v i‖ ^ 2 := by
  have h := finiteOccupationProduct_inner n v v
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem finiteOccupationProduct_norm (n : ℕ) (v : Fin n → lp (fun _ : I => ℂ) 2) :
    ‖finiteOccupationProduct n v‖ = ∏ i, ‖v i‖ := by
  have h := finiteOccupationProduct_norm_sq n v
  rw [Finset.prod_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp h

end CVQKD.Fock
