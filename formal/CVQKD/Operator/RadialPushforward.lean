import CVQKD.Operator.ColumnRadial
import CVQKD.Operator.RadialSpectrum
import CVQKD.Operator.RadialMass

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

/-- Ordinary entry-volume pushforward for every symmetric measurable
nonnegative function of the actual squared singular values. Unordered
coordinates have coefficient π⁴/2; the spectral indexing need not be ordered. -/
theorem lintegral_singularSquares
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A : ParameterMatrix, F (singularSquareX A) (singularSquareY A)) =
      ENNReal.ofReal (Real.pi^4/2) * ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0,
        ENNReal.ofReal ((p.1-p.2)^2) * F p.1 p.2 := by
  calc
    _ = ∫⁻ A : ParameterMatrix, radialInvariantLift F
        ((A.conjTranspose*A).trace.re) (Complex.normSq A.det) := by
      apply lintegral_congr
      intro A
      exact (radialInvariantLift_matrix F hsym A).symm
    _ = _ := by
      rw [lintegral_matrix_gram_columns _ (measurable_radialInvariantLift F hF),
        lintegral_column_eq_unordered _ (measurable_radialInvariantLift F hF)]
      simp_rw [radialInvariantLift_sum_prod F hsym]
      rw [← mul_assoc, ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv]
      norm_num

theorem measurable_symmetric_singularSquares
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    Measurable (fun A : ParameterMatrix => F (singularSquareX A) (singularSquareY A)) := by
  have hm : Measurable (fun A : ParameterMatrix =>
      (((A.conjTranspose*A).trace.re),Complex.normSq A.det)) := by fun_prop
  convert! (measurable_radialInvariantLift F hF).comp hm using 1
  funext A
  exact (radialInvariantLift_matrix F hsym A).symm

/-- The same unordered formula on the closed nonnegative quadrant; the axes
are removed only by the proved Lebesgue null-boundary equality. -/
theorem lintegral_singularSquares_nonnegativeQuadrant
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A : ParameterMatrix, F (singularSquareX A) (singularSquareY A)) =
      ENNReal.ofReal (Real.pi^4/2) * ∫⁻ p in Ici (0:ℝ) ×ˢ Ici 0,
        ENNReal.ofReal ((p.1-p.2)^2) * F p.1 p.2 := by
  rw [lintegral_singularSquares F hF hsym]
  congr 1
  exact setLIntegral_congr (Measure.set_prod_ae_eq Ioi_ae_eq_Ici Ioi_ae_eq_Ici)

def radialParameterDensity (n : ℕ) (x y : ℝ) : ℝ :=
  Gaussian.aN n / Real.pi^4 * ((1-x)*(1-y))⁻¹^4

theorem radialParameterDensity_nonneg {n : ℕ} (hn : 4 ≤ n) (x y : ℝ) :
    0 ≤ radialParameterDensity n x y := by
  have ha := Gaussian.aN_nonneg hn
  unfold radialParameterDensity
  positivity

theorem radialDensity_eq_parameterDensity (n : ℕ) (x y : ℝ) :
    Gaussian.radialDensity n x y =
      (Real.pi^4/2)*(x-y)^2*radialParameterDensity n x y := by
  simp only [Gaussian.radialDensity, radialParameterDensity, div_eq_mul_inv,
    _root_.mul_inv_rev, mul_pow]
  field_simp [Real.pi_ne_zero]

/-- Exact invariant-measure radial formula. The parameter domain is the
actual open matrix ball, and the right side uses the established q_n. -/
theorem lintegral_manuscriptMeasure_singularSquares (n : ℕ)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A, F (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n) =
      ∫⁻ p in Gaussian.unitSquare, ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) *
        F p.1 p.2 ∂(volume.prod volume) := by
  let s : Set (ℝ × ℝ) := Iio 1 ×ˢ Iio 1
  let G : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    s.indicator (fun p => ENNReal.ofReal (radialParameterDensity n p.1 p.2) * F p.1 p.2) (x,y)
  have hρ : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (radialParameterDensity n p.1 p.2)) := by
    unfold radialParameterDensity
    fun_prop
  have hG : Measurable (Function.uncurry G) :=
    (hρ.mul hF).indicator (measurableSet_Iio.prod measurableSet_Iio)
  have hGsym : ∀ x y, G x y = G y x := by
    intro x y
    have he : radialParameterDensity n x y = radialParameterDensity n y x := by
      simp only [radialParameterDensity, mul_comm (1-x) (1-y)]
    dsimp [G, s]
    by_cases h : x < 1 ∧ y < 1
    · simp [indicator, h.1, h.2, he, hsym x y]
    · have h' : ¬(y < 1 ∧ x < 1) := by tauto
      simp [indicator, h, h']
  have hρA : Measurable (fun A : ParameterMatrix => ENNReal.ofReal
      (Gaussian.aN n / Real.pi^4 * (normalizingDeterminant A)⁻¹^4)) :=
    (measurable_const.mul (continuous_normalizingDeterminant.measurable.inv.pow_const 4)).ennreal_ofReal
  rw [manuscriptMeasure, lintegral_withDensity_eq_lintegral_mul _ hρA
    (measurable_symmetric_singularSquares F hF hsym),
    ← lintegral_indicator measurableSet_matrixBall]
  have hleft : (∫⁻ A : ParameterMatrix, matrixBall.indicator
      (fun A => ENNReal.ofReal (Gaussian.aN n / Real.pi^4 * (normalizingDeterminant A)⁻¹^4) *
        F (singularSquareX A) (singularSquareY A)) A) =
      ∫⁻ A : ParameterMatrix, G (singularSquareX A) (singularSquareY A) := by
    apply lintegral_congr
    intro A
    by_cases hA : A ∈ matrixBall
    · have hxy := (matrixBall_iff_singularSquares A).mp hA
      simp [G, s, indicator, hA, hxy.1, hxy.2, radialParameterDensity, normalizingDeterminant]
    · have hxy := mt (matrixBall_iff_singularSquares A).mpr hA
      simp [G, s, indicator, hA, hxy]
  change (∫⁻ A : ParameterMatrix, matrixBall.indicator
      (fun A => ENNReal.ofReal (Gaussian.aN n / Real.pi^4 * (normalizingDeterminant A)⁻¹^4) *
        F (singularSquareX A) (singularSquareY A)) A) = _
  rw [hleft, lintegral_singularSquares G hG hGsym,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0, s.indicator
        (fun p => ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) * F p.1 p.2) p := by
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ s
      · dsimp only [G]
        rw [indicator_of_mem hp, indicator_of_mem hp]
        rw [← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi^4/2),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.pi^4/2)*(p.1-p.2)^2),
          ← radialDensity_eq_parameterDensity]
      · dsimp only [G]
        rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero, mul_zero]
    _ = _ := by
      rw [lintegral_indicator (measurableSet_Iio.prod measurableSet_Iio),
        Measure.restrict_restrict (measurableSet_Iio.prod measurableSet_Iio)]
      have hs : s ∩ (Ioi (0:ℝ) ×ˢ Ioi 0) = Gaussian.unitSquare := by
        ext p
        simp only [s, Gaussian.unitSquare, mem_inter_iff, mem_prod, mem_Iio, mem_Ioi, mem_Ioo]
        tauto
      rw [hs]
      rfl

theorem lintegral_truncated_singularSquares (n : ℕ) (η : ℝ)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A, F (singularSquareX A) (singularSquareY A) ∂truncatedMeasure n η) =
      ∫⁻ p in (Iic η ×ˢ Iic η) ∩ Gaussian.unitSquare,
        ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) * F p.1 p.2
          ∂(volume.prod volume) := by
  let G := fun x y => (Iic η ×ˢ Iic η).indicator (Function.uncurry F) (x,y)
  have hm : Measurable (Function.uncurry G) := hF.indicator
    (measurableSet_Iic.prod measurableSet_Iic)
  have hs : ∀ x y, G x y = G y x := by
    intro x y
    dsimp [G]
    by_cases h : x ≤ η ∧ y ≤ η
    · simp [indicator, h.1, h.2, hsym x y]
    · have h' : ¬(y ≤ η ∧ x ≤ η) := by tauto
      simp [indicator, h, h']
  rw [truncatedMeasure, ← lintegral_indicator (measurableSet_truncatedDomain η)]
  calc
    _ = ∫⁻ A, G (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n := by
      apply lintegral_congr
      intro A
      simp only [G, indicator, truncatedDomain_iff_singularSquares, mem_prod, mem_Iic,
        Function.uncurry_apply_pair]
    _ = _ := by
      rw [lintegral_manuscriptMeasure_singularSquares n G hm hs]
      calc
        _ = ∫⁻ p in Gaussian.unitSquare, (Iic η ×ˢ Iic η).indicator
            (fun p => ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2)*F p.1 p.2) p
              ∂(volume.prod volume) := by
          apply lintegral_congr
          intro p
          simp [G, indicator, Prod.le_def]
        _ = _ := by
          rw [lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic),
            Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Iic)]

theorem truncatedMeasure_univ {n : ℕ} (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    truncatedMeasure n η univ = ENNReal.ofReal (normalizingMass n η) := by
  have h := lintegral_truncated_singularSquares n η (fun _ _ => 1) measurable_const
    (fun _ _ => rfl)
  simp only [lintegral_const, one_mul, mul_one] at h
  rw [h]
  have hs : (Iic η ×ˢ Iic η) ∩ Gaussian.unitSquare = Ioc (0:ℝ) η ×ˢ Ioc 0 η := by
    ext p
    simp only [Gaussian.unitSquare, mem_inter_iff, mem_prod, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨hx,hy⟩,⟨⟨hx0,_⟩,⟨hy0,_⟩⟩⟩; exact ⟨⟨hx0,hx⟩,⟨hy0,hy⟩⟩
    · rintro ⟨⟨hx0,hx⟩,⟨hy0,hy⟩⟩
      exact ⟨⟨hx,hy⟩,⟨⟨hx0,hx.trans_lt hη1⟩,⟨hy0,hy.trans_lt hη1⟩⟩⟩
  rw [hs, setLIntegral_congr (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc.symm Ioo_ae_eq_Ioc.symm)]
  exact lintegral_radialDensity_square hn hη0 hη1

theorem truncatedMeasure_real_univ {n : ℕ} (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (truncatedMeasure n η).real univ = normalizingMass n η := by
  have ha := Gaussian.aN_nonneg hn
  rw [Measure.real, truncatedMeasure_univ hn hη0 hη1, ENNReal.toReal_ofReal]
  unfold normalizingMass
  positivity

theorem lintegral_omitted_singularSquares (n : ℕ) (η : ℝ)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A in (truncatedDomain η)ᶜ,
      F (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n) =
      ∫⁻ p in Gaussian.omittedRegion η,
        ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) * F p.1 p.2
          ∂(volume.prod volume) := by
  let t : Set (ℝ × ℝ) := {p | η < p.1 ∨ η < p.2}
  have htm : MeasurableSet t :=
    (measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd)
  let G := fun x y => t.indicator (Function.uncurry F) (x,y)
  have hm : Measurable (Function.uncurry G) := hF.indicator htm
  have hs : ∀ x y, G x y = G y x := by
    intro x y
    simp only [G, t, indicator, mem_ofPred_eq, Function.uncurry_apply_pair]
    simp only [or_comm, hsym x y]
  rw [← lintegral_indicator (measurableSet_truncatedDomain η).compl]
  calc
    _ = ∫⁻ A, G (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n := by
      apply lintegral_congr
      intro A
      simp only [G, t, indicator, mem_compl_iff, truncatedDomain_iff_singularSquares,
        not_and_or, not_le, mem_ofPred_eq, Function.uncurry_apply_pair]
    _ = _ := by
      rw [lintegral_manuscriptMeasure_singularSquares n G hm hs]
      calc
        _ = ∫⁻ p in Gaussian.unitSquare, t.indicator
            (fun p => ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2)*F p.1 p.2) p
              ∂(volume.prod volume) := by
          apply lintegral_congr
          intro p
          simp [G, t, indicator]
        _ = _ := by
          rw [lintegral_indicator htm, Measure.restrict_restrict htm]
          have he : t ∩ Gaussian.unitSquare = Gaussian.omittedRegion η := by
            ext p; simp only [t, Gaussian.omittedRegion, mem_inter_iff, mem_ofPred_eq, and_comm]
          rw [he]

theorem ae_matrixBall_manuscriptMeasure (n : ℕ) :
    ∀ᵐ A ∂manuscriptMeasure n, A ∈ matrixBall := by
  unfold manuscriptMeasure
  exact (ae_restrict_mem measurableSet_matrixBall).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

/-- The omitted-domain trace-density identity for the actual normalized
physical sector, including all boundary and singular-parameter cases. -/
theorem lintegral_omitted_normalizedSector_norm_sq {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    (∫⁻ A in (truncatedDomain η)ᶜ, ENNReal.ofReal (‖normalizedSector n k A‖^2)
      ∂manuscriptMeasure n) = ENNReal.ofReal (Gaussian.radialOmittedIntegral n k η) := by
  let F := fun x y => ENNReal.ofReal (Gaussian.degreeProbability n k x y)
  have hm : Measurable (Function.uncurry F) := by
    unfold F Gaussian.degreeProbability
    fun_prop
  have hs : ∀ x y, F x y = F y x := fun x y =>
    congrArg ENNReal.ofReal (degreeProbability_symmetric n k x y)
  have he : (∫⁻ A in (truncatedDomain η)ᶜ, ENNReal.ofReal (‖normalizedSector n k A‖^2)
      ∂manuscriptMeasure n) =
      ∫⁻ A in (truncatedDomain η)ᶜ, F (singularSquareX A) (singularSquareY A)
        ∂manuscriptMeasure n := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_matrixBall_manuscriptMeasure n)] with A hA
    rw [normalizedSector_norm_sq n (by omega) A hA k]
  rw [he, lintegral_omitted_singularSquares n η F hm hs]
  have hint := (Gaussian.radialTail_integrable_nonneg hn k η).1
  have hnon : 0 ≤ᵐ[(volume.prod volume).restrict (Gaussian.omittedRegion η)]
      Gaussian.radialSectorDensity n k := by
    have hset : MeasurableSet (Gaussian.omittedRegion η) := by
      unfold Gaussian.omittedRegion Gaussian.unitSquare
      measurability
    filter_upwards [ae_restrict_mem hset] with p hp
    exact (Gaussian.radialSectorDensity_bounds hn k hp.1).1
  rw [Gaussian.radialOmittedIntegral_eq_radialTail, Gaussian.radialTail,
    ofReal_integral_eq_lintegral_ofReal hint hnon]
  apply lintegral_congr
  intro p
  dsimp only [F, Gaussian.radialSectorDensity]
  rw [← ENNReal.ofReal_mul (radialDensity_nonneg hn p.1 p.2), mul_comm]

theorem integrableOn_omitted_normalizedSector_norm_sq {n : ℕ} (hn : 4 ≤ n)
    (k : ℕ) (η : ℝ) :
    IntegrableOn (fun A => ‖normalizedSector n k A‖^2) (truncatedDomain η)ᶜ (manuscriptMeasure n) := by
  refine ⟨(continuous_normalizedSector n k).norm.pow 2 |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_sq]
  rw [lintegral_omitted_normalizedSector_norm_sq hn k η]
  exact ENNReal.ofReal_lt_top

theorem integral_omitted_normalizedSector_norm_sq {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖^2 ∂manuscriptMeasure n) =
      Gaussian.radialOmittedIntegral n k η := by
  have hi := integrableOn_omitted_normalizedSector_norm_sq hn k η
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun A => sq_nonneg _))
      hi.aestronglyMeasurable, lintegral_omitted_normalizedSector_norm_sq hn k η,
    ENNReal.toReal_ofReal]
  rw [Gaussian.radialOmittedIntegral_eq_radialTail]
  exact (Gaussian.radialTail_integrable_nonneg hn k η).2

end CVQKD.Operator
