import CVQKD.Discrete.Assembly.Combined
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)

omit [Fintype J] in
theorem row_error [IsFiniteMeasure μ] {b : X → ℂ}
    {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G)
    {c : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c) (W : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (j : J) (r : Words n m) :
    (∫⁻ y : Outcome n, mass (W (assembled T L U μ b F (y,r) j - assembled T L U μ b G (y,r) j))) ≤
      ENNReal.ofReal c * ∫⁻ x, ∫⁻ y, mass (W
        (testedRow T L (U j) (fun x => F x - G x) r y x)) ∂volume ∂μ := by
  let V := testedRow T L (U j) (fun x => F x - G x) r
  have hm := W.continuous.comp_aestronglyMeasurable
    (tested_meas T L (Wave.diff hf.1 hg.1) (U j) r)
  have he : AEMeasurable (Function.uncurry (fun x y => mass (W (V y x)))) (μ.prod volume) :=
    (hm.norm.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_lintegral_swap he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [tested_square T L hf (U j) r,tested_square T L hg (U j) r,
    assembled_difference T L U hb hf hg j r] with y h1 h2 h3
  have hv : MemLp (V y) 2 μ := by
    refine (h1.sub h2).ae_eq (Eventually.of_forall fun x => ?_)
    by_cases hy : y ∈ T.accepted r <;> simp [V,testedRow,rotatedRow,hy]
  have hw := W.comp_memLp' hv
  have hi : Integrable (fun x => ‖W (V y x)‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hw.1).mp hw
  change mass (W (assembled T L U μ b F (y,r) j - assembled T L U μ b G (y,r) j)) ≤
    ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (‖W (V y x)‖^2) ∂μ
  rw [h3,← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_mul (le_trans (integral_nonneg (fun _ => sq_nonneg _)) hc)]
  exact ENNReal.ofReal_le_ofReal (coherent_test hb hv W hc)

theorem sample_lower (f : Sample n m → ℝ≥0∞) (hf : AEMeasurable f (sampleMeasure n m)) :
    (∫⁻ z, f z ∂sampleMeasure n m) =
      ENNReal.ofReal ((Real.pi⁻¹)^n) * ∑ r : Words n m, ∫⁻ y, f (y,r) := by
  have hp : ENNReal.ofReal ((Real.pi⁻¹)^n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hh : AEMeasurable f ((volume : Measure (Outcome n)).prod Measure.count) :=
    ⟨hf.mk f,hf.measurable_mk,(Measure.ae_ennreal_smul_measure_iff hp).mp hf.ae_eq_mk⟩
  rw [sampleMeasure,lintegral_smul_measure,smul_eq_mul,lintegral_prod_symm f hh,
    lintegral_count,tsum_fintype]


omit [CompleteSpace H] in
theorem combined_mass [IsProbabilityMeasure μ] {a b : Sample n m → J → H}
    (ha : ∀ j, AEStronglyMeasurable (fun z => a z j) (sampleMeasure n m))
    (hb : ∀ j, AEStronglyMeasurable (fun z => b z j) (sampleMeasure n m))
    (W : J → H →L[ℂ] H) (p : J → Words n m → X → ℝ≥0∞)
    {c t : ℝ} (hc : 0 ≤ c)
    (hx : ∀ j r, (∫⁻ y : Outcome n, mass (W j (a (y,r) j - b (y,r) j))) ≤
        ENNReal.ofReal c * ∫⁻ x, p j r x ∂μ)
    (hp : ∀ᵐ x ∂μ, ∑ j, ∑ r, p j r x ≤ ENNReal.ofReal (Real.pi^n * t)) :
    (∫⁻ z, ∑ j, mass (W j (a z j - b z j)) ∂sampleMeasure n m) ≤ ENNReal.ofReal (c*t) := by
  let f (j : J) (z : Sample n m) := mass (W j (a z j - b z j))
  have hm (j : J) : AEMeasurable (f j) (sampleMeasure n m) :=
    (((W j).continuous.comp_aestronglyMeasurable
      ((ha j).sub (hb j))).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_finsetSum' _ (f := f) (fun j _ => hm j)]
  simp_rw [sample_lower _ (hm _)]
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun r _ => hx j r)) ?_
  simp_rw [← Finset.mul_sum]
  have hi : ∑ j, ∑ r, (∫⁻ x, p j r x ∂μ) ≤ ENNReal.ofReal (Real.pi^n * t) := by
    refine le_trans (Finset.sum_le_sum (fun j _ => sum_lower (p j))) ?_
    refine le_trans (sum_lower (fun j x => ∑ r, p j r x)) ?_
    exact (lintegral_mono_ae hp).trans_eq (by simp)
  refine le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hi)) ?_
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (by positivity),
    inv_pow]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))

end CVQKD.Discrete
