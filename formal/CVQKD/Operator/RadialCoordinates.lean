import CVQKD.Resolution.MatrixBallMass
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Focused real eigenvalue coordinates for the complex two-column Gram integral.
The input u is the squared norm of the nonzero first column. The ordered
eigenvalues x>u>y>0 map to the two positive squared column coordinates. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
namespace CVQKD.Operator

def radialColumnMap (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1-u)*(u-p.2)/u, p.1*p.2/u)

def radialColumnDomain (u : ℝ) : Set (ℝ × ℝ) := Ioi u ×ˢ Ioo 0 u

def radialColumnDerivative (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(u-p.2)/u, (u-p.1)/u; p.2/u, p.1/u]).toContinuousLinearMap

theorem hasFDerivAt_radialColumnMap (u : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (radialColumnMap u) (radialColumnDerivative u p) p := by
  unfold radialColumnDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (((hasFDerivAt_fst.sub_const u).mul
    ((hasFDerivAt_const (𝕜 := ℝ) u p).sub hasFDerivAt_snd)).mul_const u⁻¹).prodMk
    ((hasFDerivAt_fst.mul hasFDerivAt_snd).mul_const u⁻¹) using 1
  ext <;> simp [sub_eq_add_neg, add_mul, mul_add, div_eq_mul_inv] <;> ring

theorem det_radialColumnDerivative {u : ℝ} (hu : u ≠ 0) (p : ℝ × ℝ) :
    (radialColumnDerivative u p).det = (p.1-p.2)/u := by
  simp only [radialColumnDerivative, LinearMap.det_toContinuousLinearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of]
  field_simp
  ring

theorem radialColumnMap_sum {u : ℝ} (hu : u ≠ 0) (p : ℝ × ℝ) :
    u+(radialColumnMap u p).1+(radialColumnMap u p).2 = p.1+p.2 := by
  dsimp [radialColumnMap]
  field_simp
  ring

theorem radialColumnMap_prod {u : ℝ} (hu : u ≠ 0) (p : ℝ × ℝ) :
    u*(radialColumnMap u p).2 = p.1*p.2 := by
  dsimp [radialColumnMap]
  field_simp

theorem radialColumnMap_mapsTo {u : ℝ} (hu : 0 < u) :
    MapsTo (radialColumnMap u) (radialColumnDomain u) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  constructor
  · exact div_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy.2)) hu
  · exact div_pos (mul_pos (hu.trans hx) hy.1) hu

theorem radialColumnMap_injOn {u : ℝ} (hu : 0 < u) :
    InjOn (radialColumnMap u) (radialColumnDomain u) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨x',y'⟩ ⟨hx',hy'⟩ he
  simp only [mem_Ioi, mem_Ioo] at hx hy hx' hy'
  have hs := radialColumnMap_sum hu.ne' (x,y)
  have hs' := radialColumnMap_sum hu.ne' (x',y')
  have hp := radialColumnMap_prod hu.ne' (x,y)
  have hp' := radialColumnMap_prod hu.ne' (x',y')
  rw [he] at hs hp
  have heS : x+y=x'+y' := hs.symm.trans hs'
  have heP : x*y=x'*y' := hp.symm.trans hp'
  have hroots : (x-x')*(x-y')=0 := by nlinarith [mul_eq_mul_left_iff.mpr (Or.inl heS : x+y=x'+y' ∨ x=0)]
  rcases mul_eq_zero.mp hroots with h | h
  · have hxx : x=x' := sub_eq_zero.mp h
    exact Prod.ext hxx (by linarith)
  · have : x=y' := sub_eq_zero.mp h
    linarith [hy'.2]

theorem radialColumnMap_surjOn {u : ℝ} (hu : 0 < u) :
    SurjOn (radialColumnMap u) (radialColumnDomain u) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨v,w⟩ ⟨hv,hw⟩
  change 0 < v at hv
  change 0 < w at hw
  let s := u+v+w
  let d := Real.sqrt (s^2-4*u*w)
  have huv : 0 < u*v := mul_pos hu hv
  have huw : 0 < u*w := mul_pos hu hw
  have hdisc : 0 ≤ s^2-4*u*w := by dsimp [s]; nlinarith [sq_nonneg (u-v-w)]
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = s^2-4*u*w := Real.sq_sqrt hdisc
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hds : d < s := by nlinarith
  have hdu : 2*u-s < d := by dsimp [s] at *; nlinarith
  have hud : s-2*u < d := by dsimp [s] at *; nlinarith
  refine ⟨((s+d)/2,(s-d)/2), ⟨?_,?_,?_⟩, ?_⟩
  · change u < (s+d)/2; linarith
  · change 0 < (s-d)/2; linarith
  · change (s-d)/2 < u; linarith
  · apply Prod.ext <;> dsimp [radialColumnMap]
    · apply (div_eq_iff hu.ne').mpr
      dsimp [s] at *
      nlinarith
    · apply (div_eq_iff hu.ne').mpr
      nlinarith

theorem radialColumnMap_image {u : ℝ} (hu : 0 < u) :
    radialColumnMap u '' radialColumnDomain u = Ioi 0 ×ˢ Ioi 0 :=
  Subset.antisymm (radialColumnMap_mapsTo hu).image_subset (radialColumnMap_surjOn hu)

theorem lintegral_radialColumnMap {u : ℝ} (hu : 0 < u)
    (H : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ p in Ioi 0 ×ˢ Ioi 0, H (u+p.1+p.2) (u*p.2)) =
      ∫⁻ p in radialColumnDomain u,
        ENNReal.ofReal ((p.1-p.2)/u) * H (p.1+p.2) (p.1*p.2) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (ℝ × ℝ))
    (measurableSet_Ioi.prod measurableSet_Ioo : MeasurableSet (radialColumnDomain u))
    (fun p _ => (hasFDerivAt_radialColumnMap u p).hasFDerivWithinAt)
    (radialColumnMap_injOn hu) (fun p => H (u+p.1+p.2) (u*p.2))
  change (∫⁻ x in radialColumnMap u '' radialColumnDomain u,
    H (u+x.1+x.2) (u*x.2)) = _ at h
  rw [radialColumnMap_image hu] at h
  rw [h]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  dsimp only
  rw [det_radialColumnDerivative hu.ne',
    abs_of_pos (div_pos (sub_pos.mpr (hy.2.trans hx)) hu),
    radialColumnMap_sum hu.ne', radialColumnMap_prod hu.ne']

def radialOrderedChamber : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}

theorem measurableSet_radialOrderedChamber : MeasurableSet radialOrderedChamber := by
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)

theorem measurable_radialColumnDomain_indicator
    (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    Measurable (fun q : ℝ × (ℝ × ℝ) =>
      (radialColumnDomain q.1).indicator G q.2) := by
  have hset : MeasurableSet {q : ℝ × (ℝ × ℝ) |
      q.1 < q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 < q.1} := by measurability
  exact (hG.comp measurable_snd).indicator hset

theorem lintegral_interlacing (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ u in Ioi (0:ℝ), ∫⁻ p in radialColumnDomain u, G p) =
      ∫⁻ p in radialOrderedChamber, ENNReal.ofReal (p.1-p.2) * G p := by
  let F := fun u : ℝ => fun p : ℝ × ℝ => (radialColumnDomain u).indicator G p
  have hFm : Measurable (Function.uncurry F) :=
    measurable_radialColumnDomain_indicator G hG
  have hFu (u : ℝ) : (∫⁻ p, F u p) = ∫⁻ p in radialColumnDomain u, G p := by
    exact lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo) G
  have hzero (u : ℝ) (hu : u ∉ Ioi (0:ℝ)) : (∫⁻ p, F u p) = 0 := by
    have hd : radialColumnDomain u = ∅ := by
      ext p
      simp only [radialColumnDomain, mem_prod, mem_Ioi, mem_Ioo, mem_empty_iff_false,
        iff_false, not_and]
      intro _ hy hyu
      exact hu (hy.trans hyu)
    simp [F, hd]
  have houter : (∫⁻ u in Ioi (0:ℝ), ∫⁻ p, F u p) = ∫⁻ u, ∫⁻ p, F u p := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ Ioi (0:ℝ)
    · exact indicator_of_mem hu _
    · simp [indicator_of_notMem hu, hzero u hu]
  simp_rw [← hFu]
  rw [houter, lintegral_lintegral_swap hFm.aemeasurable,
    ← lintegral_indicator measurableSet_radialOrderedChamber]
  apply lintegral_congr
  intro p
  by_cases hy : 0 < p.2
  · have he : (fun u => F u p) = (Ioo p.2 p.1).indicator (fun _ => G p) := by
      funext u
      simp only [F, indicator, radialColumnDomain, mem_prod, mem_Ioi, mem_Ioo]
      congr 1
      exact propext (by tauto)
    rw [he, lintegral_indicator measurableSet_Ioo, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    by_cases hxy : p.2 < p.1
    · rw [indicator_of_mem (show p ∈ radialOrderedChamber from ⟨hy,hxy⟩)]
      exact mul_comm _ _
    · rw [indicator_of_notMem (show p ∉ radialOrderedChamber from fun h => hxy h.2)]
      rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hxy)), mul_zero]
  · have he : (fun u => F u p) = 0 := by
      funext u
      exact indicator_of_notMem (fun h => hy h.2.1) _
    rw [he]
    change (∫⁻ _ : ℝ, 0) = _
    rw [lintegral_zero]
    exact (indicator_of_notMem (fun h => hy h.1) _).symm

/-- The exact column-to-ordered-eigenvalue integral. There is no hidden factor
of two here: the ordered chamber has x>y>0. -/
theorem lintegral_column_eq_ordered
    (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) :
    (∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal u *
      ∫⁻ p in Ioi 0 ×ˢ Ioi 0, H (u+p.1+p.2) (u*p.2)) =
      ∫⁻ p in radialOrderedChamber,
        ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2) := by
  let G := fun p : ℝ × ℝ => ENNReal.ofReal (p.1-p.2) * H (p.1+p.2) (p.1*p.2)
  have hG : Measurable G := (measurable_fst.sub measurable_snd).ennreal_ofReal.mul
    (hH.comp ((measurable_fst.add measurable_snd).prodMk
      (measurable_fst.mul measurable_snd)))
  calc
    _ = ∫⁻ u in Ioi (0:ℝ), ∫⁻ p in radialColumnDomain u, G p := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [lintegral_radialColumnMap hu,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      dsimp only [G]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hu.le]
      congr 2
      exact mul_div_cancel₀ _ hu.ne'
    _ = ∫⁻ p in radialOrderedChamber, ENNReal.ofReal (p.1-p.2) * G p :=
      lintegral_interlacing G hG
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_radialOrderedChamber
      intro p hp
      dsimp only [G]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp.2.le), sq]

theorem lintegral_radial_quadrant_eq_twice_ordered
    (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) :
    (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0,
      ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2)) =
      2 * ∫⁻ p in radialOrderedChamber,
        ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2) := by
  let G := fun p : ℝ × ℝ =>
    ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2)
  have hG : Measurable G :=
    ((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal.mul
      (hH.comp ((measurable_fst.add measurable_snd).prodMk
        (measurable_fst.mul measurable_snd)))
  let F := radialOrderedChamber.indicator G
  have hF : Measurable F := hG.indicator measurableSet_radialOrderedChamber
  have hswap (p : ℝ × ℝ) : G p.swap = G p := by
    dsimp [G]
    rw [add_comm p.2, mul_comm p.2, sub_sq_comm]
  have hsplit : (Ioi (0:ℝ) ×ˢ Ioi 0).indicator G =
      fun p => F p + F p.swap := by
    funext p
    by_cases hp : p ∈ Ioi (0:ℝ) ×ˢ Ioi 0
    · rw [indicator_of_mem hp]
      rcases lt_trichotomy p.2 p.1 with h | h | h
      · rw [show F p = G p from indicator_of_mem
          (show p ∈ radialOrderedChamber from ⟨hp.2,h⟩) _]
        have hnot : p.swap ∉ radialOrderedChamber := by
          intro he; exact (lt_asymm h he.2)
        rw [show F p.swap = 0 from indicator_of_notMem hnot _, add_zero]
      · have he : G p = 0 := by simp [G, h]
        have hnot : p ∉ radialOrderedChamber := by intro he; exact (ne_of_lt he.2) h
        have hnot' : p.swap ∉ radialOrderedChamber := by
          intro he; exact (ne_of_lt he.2) h.symm
        rw [he, show F p = 0 from indicator_of_notMem hnot _,
          show F p.swap = 0 from indicator_of_notMem hnot' _, add_zero]
      · have hnot : p ∉ radialOrderedChamber := by intro he; exact (lt_asymm h he.2)
        rw [show F p = 0 from indicator_of_notMem hnot _,
          show F p.swap = G p.swap from indicator_of_mem
            (show p.swap ∈ radialOrderedChamber from ⟨hp.1,h⟩) _, zero_add, hswap]
    · have hnot : p ∉ radialOrderedChamber := by
        intro he; exact hp ⟨he.1.trans he.2,he.1⟩
      have hnot' : p.swap ∉ radialOrderedChamber := by
        intro he; exact hp ⟨he.1,he.1.trans he.2⟩
      rw [indicator_of_notMem hp, show F p = 0 from indicator_of_notMem hnot _,
        show F p.swap = 0 from indicator_of_notMem hnot' _, add_zero]
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0, G p) = 2 * ∫⁻ p in radialOrderedChamber, G p
  rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi), hsplit,
    lintegral_add_left hF]
  have he : (∫⁻ p : ℝ × ℝ, F p.swap) = ∫⁻ p, F p := by
    exact lintegral_prod_swap F
  rw [he, ← two_mul, lintegral_indicator measurableSet_radialOrderedChamber]

/-- The unordered formula has exactly one half of the ordered coefficient.
Trace/determinant functions are symmetric automatically. -/
theorem lintegral_column_eq_unordered
    (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) :
    (∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal u *
      ∫⁻ p in Ioi 0 ×ˢ Ioi 0, H (u+p.1+p.2) (u*p.2)) =
      (2:ℝ≥0∞)⁻¹ * ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0,
        ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2) := by
  rw [lintegral_column_eq_ordered H hH,
    lintegral_radial_quadrant_eq_twice_ordered H hH, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞), one_mul]

end CVQKD.Operator
