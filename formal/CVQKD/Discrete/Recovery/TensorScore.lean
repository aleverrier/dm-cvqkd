import CVQKD.Discrete.Recovery.Spectator
import CVQKD.Fock.FiniteOccupationProduct

/-! Tensorisation on the full countable occupation space. The cost of the
test is evaluated at the original Bob record, before any change of variables. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

abbrev TupleSpace (n : ℕ) := lp (fun _ : Fin n → Occupation (Fin 1) => ℂ) 2

def joinKet {I J : Type} : lp (fun _ : I => ℂ) 2 →L[ℂ]
    lp (fun _ : J => ℂ) 2 →L[ℂ] lp (fun _ : I × J => ℂ) 2 :=
  occupationProductBilinear.mkContinuous₂ 1 (fun x y => by
    change ‖occupationProduct x y‖ ≤ _
    rw [occupationProduct_norm, one_mul])

def prependKet (n : ℕ) : Mode →L[ℂ] TupleSpace n →L[ℂ] TupleSpace (n + 1) :=
  (ContinuousLinearMap.compL ℂ _ _ _ (occupationReindex
    (finiteTupleSplit n)).toLinearIsometry.toContinuousLinearMap).comp joinKet

def tupleCoherent {n : ℕ} (x : Fin n → ℂ) : TupleSpace n :=
  finiteOccupationProduct n (fun i => oneModeCoherent (x i))

def tupleSample {n m : ℕ} (L : Levels m →L[ℂ] Levels m) (r : Fin n → Fin m) : TupleSpace n :=
  finiteOccupationProduct n (fun i => sampleKet L (r i))

theorem prependKet_product (n : ℕ) (u : Fin (n + 1) → Mode) :
    finiteOccupationProduct (n+1) u =
      prependKet n (u 0) (finiteOccupationProduct n (fun i => u i.succ)) := by
  apply lp.ext
  funext k
  rw [finiteOccupationProduct_apply, Fin.prod_univ_succ]
  rfl

theorem tupleCoherent_cons {n : ℕ} (x : ℂ) (z : Fin n → ℂ) :
    tupleCoherent (Fin.cons x z) = prependKet n (oneModeCoherent x) (tupleCoherent z) := by
  unfold tupleCoherent
  rw [prependKet_product]
  rfl

theorem tupleSample_cons {m n : ℕ} (L : Levels m →L[ℂ] Levels m) (i : Fin m) (r : Fin n → Fin m) :
    tupleSample L (Fin.cons i r) = prependKet n (sampleKet L i) (tupleSample L r) := by
  unfold tupleSample
  rw [prependKet_product]
  rfl

theorem continuous_tupleCoherent (n : ℕ) :
    Continuous (tupleCoherent (n := n)) := by
  induction n with
  | zero =>
    have he : tupleCoherent (n := 0) = fun _ => tupleCoherent (fun _ : Fin 0 => (0 : ℂ)) :=
      funext (fun x => congrArg tupleCoherent (Subsingleton.elim _ _))
    rw [he]
    exact continuous_const
  | succ n ih =>
    have he (x : Fin (n+1) → ℂ) : tupleCoherent x =
        prependKet n (oneModeCoherent (x 0)) (tupleCoherent (fun i => x i.succ)) :=
      prependKet_product n _
    rw [funext he]
    exact ((prependKet n).continuous.comp
      (continuous_oneModeCoherent.comp (continuous_apply 0))).clm_apply
        (ih.comp (continuous_pi (fun i => continuous_apply i.succ)))

def samplePrice {n m : ℕ} (s h a : ℝ) (q : Fin m → ℂ) (y : Fin n → ℂ)
    (r : Fin n → Fin m) : ℝ≥0∞ :=
  ∏ i, scoreWeight s h a (q (r i)) (y i)

def fieldPrice {n : ℕ} (s h a : ℝ) (y x : Fin n → ℂ) : ℝ≥0∞ :=
  ∏ i, piWeight * scoreWeight s h a (x i) (y i)

theorem measurable_fieldPrice {n : ℕ} (s h a : ℝ) (y : Fin n → ℂ) :
    Measurable (fieldPrice s h a y) := by
  apply Finset.measurable_prod
  intro i _
  refine measurable_const.mul (Continuous.measurable (f := fun x : Fin n → ℂ =>
    Real.exp (-s * opticalScore h a (x i) (y i))) ?_).ennreal_ofReal
  unfold opticalScore
  fun_prop

theorem measurable_tuple_field {n : ℕ} (s h a : ℝ) (y : Fin n → ℂ) (v : TupleSpace n) :
    Measurable fun x => fieldPrice s h a y x * mass (inner ℂ (tupleCoherent x) v) :=
  (measurable_fieldPrice s h a y).mul
    (((continuous_tupleCoherent n).inner continuous_const).norm.pow 2).measurable.ennreal_ofReal

theorem lintegral_cons {n : ℕ} (f : (Fin (n+1) → ℂ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ z : Fin n → ℂ, ∫⁻ x : ℂ, f (Fin.cons x z) := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0).symm
  rw [← hp.lintegral_comp hf]
  refine (lintegral_prod_symm (μ := volume) (ν := volume) _
    (hf.comp hp.measurable).aemeasurable).trans ?_
  simp only [Function.comp_apply]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero]
  rfl

/-- Tonelli step. Integrate the tail after applying its comparison, then
replace the remaining discrete symbol at each continuous tail. -/
theorem tensor_step {m n : ℕ} (p : Fin m → ℝ≥0∞) (u : (Fin n → Fin m) → ℝ≥0∞)
    (w : ℂ → ℝ≥0∞) (v : (Fin n → ℂ) → ℝ≥0∞)
    (A : Fin m → (Fin n → Fin m) → ℝ≥0∞) (B : Fin m → (Fin n → ℂ) → ℝ≥0∞)
    (C : ℂ → (Fin n → ℂ) → ℝ≥0∞) (c d : ℝ≥0∞)
    (hp : ∀ i, p i ≠ ∞) (hv : ∀ z, v z ≠ ∞) (hc : c ≠ ∞)
    (hb : ∀ i, Measurable (fun z => v z * B i z))
    (ht : ∀ i, ∑ r, u r * A i r ≤ d * ∫⁻ z, v z * B i z)
    (hh : ∀ z, ∑ i, p i * B i z ≤ c * ∫⁻ x, w x * C x z) :
    ∑ i, ∑ r, p i * u r * A i r ≤
      c * d * ∫⁻ z, ∫⁻ x, w x * v z * C x z := by
  calc
    _ ≤ d * ∑ i, ∫⁻ z, p i * (v z * B i z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [lintegral_const_mul' _ _ (hp i), mul_left_comm d]
      exact mul_le_mul_right (ht i) _
    _ ≤ d * (c * ∫⁻ z, ∫⁻ x, w x * v z * C x z) := by
      apply mul_le_mul_right
      rw [← lintegral_finsetSum _ (f := fun i z => p i * (v z * B i z))
        (fun i _ => measurable_const.mul (hb i)),
        ← lintegral_const_mul' c _ hc]
      apply lintegral_mono
      intro z
      dsimp only
      simp_rw [mul_left_comm (p _) (v z), ← Finset.mul_sum]
      simp_rw [mul_right_comm (w _) (v z), lintegral_mul_const' (v z) _ (hv z)]
      exact (mul_le_mul_right (hh z) (v z)).trans_eq (by ac_rfl)
    _ = _ := by ac_rfl

theorem tensor_score_scalar {m n : ℕ} {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Fin n → ℂ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i)
    (v : TupleSpace n) :
    ∑ r, samplePrice s h a q y r * mass (inner ℂ (tupleSample L r) v) ≤
      (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x, fieldPrice s h a y x *
        mass (inner ℂ (tupleCoherent x) v) := by
  induction n with
  | zero =>
    have hm : (volume : Measure (Fin 0 → ℂ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_empty_univ]
    let t : TupleSpace 0 := finiteOccupationProduct 0 (fun _ => oneModeBasis 0)
    have h1 (r : Fin 0 → Fin m) : tupleSample L r = t := by
      unfold tupleSample t
      exact congrArg (finiteOccupationProduct 0) (Subsingleton.elim _ _)
    have h2 (x : Fin 0 → ℂ) : tupleCoherent x = t := by
      unfold tupleCoherent t
      exact congrArg (finiteOccupationProduct 0) (Subsingleton.elim _ _)
    simp only [samplePrice, fieldPrice, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      h1, h2, lintegral_const, hm, mul_one, Fintype.sum_unique, le_refl]
  | succ n ih =>
    let t := fun i : Fin n => y i.succ
    let d := fun i : Fin n => c i.succ
    let b := fun i => adjoint (prependKet n (sampleKet L i)) v
    let g := fun z : Fin n → ℂ => adjoint ((prependKet n).flip (tupleCoherent z)) v
    rw [← (finiteTupleSplit (I := Fin m) n).symm.sum_comp, Fintype.sum_prod_type,
      lintegral_cons _ (measurable_tuple_field s h a y v), Fin.prod_univ_succ]
    have hp (i : Fin m) (r : Fin n → Fin m) :
        samplePrice s h a q y (Fin.cons i r) =
          scoreWeight s h a (q i) (y 0) * samplePrice s h a q t r :=
      Fin.prod_univ_succ _
    have hf (x : ℂ) (z : Fin n → ℂ) : fieldPrice s h a y (Fin.cons x z) =
        (piWeight * scoreWeight s h a x (y 0)) * fieldPrice s h a t z :=
      Fin.prod_univ_succ _
    simp only [finiteTupleSplit, Equiv.coe_fn_symm_mk, hp, hf, tupleSample_cons, tupleCoherent_cons]
    refine tensor_step _ _ _ _ _ (fun i z => mass (inner ℂ (tupleCoherent z) (b i)))
      _ _ _ (fun _ => ENNReal.ofReal_ne_top) (fun z => ?_) ENNReal.ofReal_ne_top
      (fun i => measurable_tuple_field s h a t (b i)) (fun i => ?_) (fun z => ?_)
    · exact ENNReal.prod_ne_top (fun _ _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    · simp only [b, adjoint_inner_right]
      simpa only [adjoint_inner_right] using
        ih t d (fun i => hc i.succ) (fun i => hL i.succ) (adjoint (prependKet n (sampleKet L i)) v)
    · simpa only [b, g, adjoint_inner_right, ContinuousLinearMap.flip_apply] using
        scalar_score_mass hs hh a (y 0) q L (hc 0) (hL 0) (g z)

end CVQKD.Discrete
