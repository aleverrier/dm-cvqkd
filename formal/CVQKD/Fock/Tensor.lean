import CVQKD.Fock.Summability
import CVQKD.Fock.Occupation
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Concrete product-coordinate embedding of the algebraic Hilbert tensor product.
No completeness or surjectivity of the algebraic tensor product is asserted. -/
noncomputable section
open scoped TensorProduct
namespace CVQKD.Fock
variable {ι κ : Type*}

/-- A pure tensor has the product of its two actual occupation amplitudes. -/
def occupationProduct (f : lp (fun _ : ι => ℂ) 2) (g : lp (fun _ : κ => ℂ) 2) :
    lp (fun _ : ι × κ => ℂ) 2 := by
  refine ⟨fun i => f i.1 * g i.2, memℓp_gen ?_⟩
  have hf : Summable (fun i => ‖f i‖ ^ 2) := by simpa using (lp.memℓp f).summable (by norm_num)
  have hg : Summable (fun i => ‖g i‖ ^ 2) := by simpa using (lp.memℓp g).summable (by norm_num)
  simpa [norm_mul, mul_pow] using hf.mul_of_nonneg hg (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)

@[simp] theorem occupationProduct_apply (f : lp (fun _ : ι => ℂ) 2)
    (g : lp (fun _ : κ => ℂ) 2) (i : ι) (j : κ) : occupationProduct f g (i, j) = f i * g j := rfl

/-- Inner products of product-coordinate vectors factor exactly. -/
theorem occupationProduct_inner (f f' : lp (fun _ : ι => ℂ) 2)
    (g g' : lp (fun _ : κ => ℂ) 2) :
    inner ℂ (occupationProduct f g) (occupationProduct f' g') = inner ℂ f f' * inner ℂ g g' := by
  have hf := (lp.summable_inner (𝕜 := ℂ) f f').norm
  have hg := (lp.summable_inner (𝕜 := ℂ) g g').norm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum f f', lp.inner_eq_tsum g g',
    tsum_mul_tsum_of_summable_norm hf hg]
  apply tsum_congr
  intro i
  simp only [occupationProduct, RCLike.inner_apply', map_mul]
  ring

/-- Bilinear multiplication of occupation amplitudes. -/
def occupationProductBilinear : lp (fun _ : ι => ℂ) 2 →ₗ[ℂ]
    lp (fun _ : κ => ℂ) 2 →ₗ[ℂ] lp (fun _ : ι × κ => ℂ) 2 where
  toFun f :=
    { toFun := occupationProduct f
      map_add' := by
        intro g h; apply lp.ext; funext i
        change f i.1 * (g i.2 + h i.2) = f i.1 * g i.2 + f i.1 * h i.2
        ring
      map_smul' := by
        intro c g; apply lp.ext; funext i
        change f i.1 * (c * g i.2) = c * (f i.1 * g i.2)
        ring }
  map_add' := by
    intro f h; ext g i
    change (f i.1 + h i.1) * g i.2 = f i.1 * g i.2 + h i.1 * g i.2
    ring
  map_smul' := by
    intro c f; ext g i
    change (c * f i.1) * g i.2 = c * (f i.1 * g i.2)
    ring

/-- The algebraic tensor map lands in the completed product-coordinate space. -/
def occupationTensorLinear :
    (lp (fun _ : ι => ℂ) 2 ⊗[ℂ] lp (fun _ : κ => ℂ) 2) →ₗ[ℂ]
      lp (fun _ : ι × κ => ℂ) 2 := TensorProduct.lift occupationProductBilinear

@[simp] theorem occupationTensorLinear_tmul (f : lp (fun _ : ι => ℂ) 2)
    (g : lp (fun _ : κ => ℂ) 2) : occupationTensorLinear (f ⊗ₜ[ℂ] g) = occupationProduct f g := rfl

/-- The map preserves the imported Hilbert tensor inner product on every finite tensor sum. -/
theorem occupationTensorLinear_inner
    (x y : lp (fun _ : ι => ℂ) 2 ⊗[ℂ] lp (fun _ : κ => ℂ) 2) :
    inner ℂ (occupationTensorLinear x) (occupationTensorLinear y) = inner ℂ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul f' g' => simp [occupationProduct_inner]
    | add y z hy hz => simp only [map_add, inner_add_right, hy, hz]
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz]

/-- Explicit occupation-coordinate linear isometry, without a false completeness claim. -/
def occupationTensorIsometry :
    (lp (fun _ : ι => ℂ) 2 ⊗[ℂ] lp (fun _ : κ => ℂ) 2) →ₗᵢ[ℂ]
      lp (fun _ : ι × κ => ℂ) 2 :=
  occupationTensorLinear.isometryOfInner occupationTensorLinear_inner

@[simp] theorem occupationTensorIsometry_tmul (f : lp (fun _ : ι => ℂ) 2)
    (g : lp (fun _ : κ => ℂ) 2) : occupationTensorIsometry (f ⊗ₜ[ℂ] g) = occupationProduct f g := rfl

/-- Pure product states have the exact multiplicative norm. -/
theorem occupationProduct_norm (f : lp (fun _ : ι => ℂ) 2)
    (g : lp (fun _ : κ => ℂ) 2) : ‖occupationProduct f g‖ = ‖f‖ * ‖g‖ := by
  rw [← occupationTensorIsometry_tmul, LinearIsometry.norm_map, TensorProduct.norm_tmul]

/-- Reindex occupation coordinates through a proved bijection. -/
def occupationReindexLinearEquiv (e : ι ≃ κ) :
    lp (fun _ : κ => ℂ) 2 ≃ₗ[ℂ] lp (fun _ : ι => ℂ) 2 where
  toFun f := ⟨fun i => f (e i), memℓp_gen (by
    have h : Summable (fun i => ‖f i‖ ^ 2) := by
      simpa using (lp.memℓp f).summable (by norm_num)
    simpa only [Function.comp_def, ENNReal.toReal_ofNat, Real.rpow_two] using e.summable_iff.mpr h)⟩
  invFun f := ⟨fun i => f (e.symm i), memℓp_gen (by
    have h : Summable (fun i => ‖f i‖ ^ 2) := by
      simpa using (lp.memℓp f).summable (by norm_num)
    simpa only [Function.comp_def, ENNReal.toReal_ofNat, Real.rpow_two] using e.symm.summable_iff.mpr h)⟩
  left_inv f := by apply lp.ext; funext i; simp
  right_inv f := by apply lp.ext; funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := by apply lp.ext; rfl

def occupationReindex (e : ι ≃ κ) :
    lp (fun _ : κ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2 :=
  (occupationReindexLinearEquiv e).isometryOfInner (by
    intro f g
    change (∑' i, inner ℂ (f (e i)) (g (e i))) = ∑' i, inner ℂ (f i) (g i)
    exact e.tsum_eq (fun i => inner ℂ (f i) (g i)))

@[simp] theorem occupationReindex_apply (e : ι ≃ κ) (f : lp (fun _ : κ => ℂ) 2) (i : ι) :
    occupationReindex e f i = f (e i) := rfl

variable {M N : Type*}

/-- The disjoint union of physical modes corresponds exactly to paired occupations. -/
def modeUnionTensorIsometry : (Space M ⊗[ℂ] Space N) →ₗᵢ[ℂ] Space (M ⊕ N) :=
  (occupationReindex Finsupp.sumFinsuppEquivProdFinsupp).toLinearIsometry.comp
    occupationTensorIsometry

@[simp] theorem modeUnionTensorIsometry_tmul_apply (f : Space M) (g : Space N)
    (d : Occupation (M ⊕ N)) :
    modeUnionTensorIsometry (f ⊗ₜ[ℂ] g) d =
      f (Finsupp.sumFinsuppEquivProdFinsupp d).1 *
        g (Finsupp.sumFinsuppEquivProdFinsupp d).2 := rfl

/-- The occupation-number factorial splits across disjoint mode families. -/
theorem occupationFactorial_sumElim (d : Occupation M) (e : Occupation N) :
    occupationFactorial (d.sumElim e) = occupationFactorial d * occupationFactorial e :=
  Finsupp.prod_sumElim _ _ _

theorem occupationWeight_sumElim (d : Occupation M) (e : Occupation N) :
    occupationWeight (d.sumElim e) = occupationWeight d * occupationWeight e := by
  simp only [occupationWeight, occupationFactorial_sumElim, Nat.cast_mul]
  exact Real.sqrt_mul (Nat.cast_nonneg _) _

variable [DecidableEq M] [DecidableEq N]

/-- The isometry maps the two physical occupation kets to their combined ket. -/
theorem modeUnionTensorIsometry_ket (d : Occupation M) (e : Occupation N) :
    modeUnionTensorIsometry (occupationKet d ⊗ₜ[ℂ] occupationKet e) =
      occupationKet (d.sumElim e) := by
  apply lp.ext
  funext a
  rw [modeUnionTensorIsometry_tmul_apply]
  simp only [occupationKet_apply]
  have ha : a = d.sumElim e ↔ (Finsupp.sumFinsuppEquivProdFinsupp a).1 = d ∧
      (Finsupp.sumFinsuppEquivProdFinsupp a).2 = e := by
    change a = Finsupp.sumFinsuppEquivProdFinsupp.symm (d, e) ↔ _
    rw [Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [ha]
  split_ifs <;> simp_all

/-- Multiplying finite polynomials on disjoint physical modes is their actual tensor product. -/
theorem modeUnionTensorIsometry_polynomial (p : MvPolynomial M ℂ) (q : MvPolynomial N ℂ) :
    modeUnionTensorIsometry (polynomialVector p ⊗ₜ[ℂ] polynomialVector q) =
      polynomialVector (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add, TensorProduct.add_tmul, add_mul, hp, hr]
  | monomial d a =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr =>
      simp only [map_add, TensorProduct.tmul_add, mul_add, hq, hr]
    | monomial e b =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul, ← Finsupp.sumElim_eq_add,
        polynomialVector_monomial, polynomialVector_monomial, polynomialVector_monomial,
        TensorProduct.smul_tmul_smul, map_smul,
        modeUnionTensorIsometry_ket, occupationWeight_sumElim]
      push_cast
      congr 1
      ring

end CVQKD.Fock
#print axioms CVQKD.Fock.occupationTensorIsometry
#print axioms CVQKD.Fock.occupationProduct_inner
#print axioms CVQKD.Fock.occupationProduct_norm

#print axioms CVQKD.Fock.occupationReindex
#print axioms CVQKD.Fock.modeUnionTensorIsometry_polynomial
