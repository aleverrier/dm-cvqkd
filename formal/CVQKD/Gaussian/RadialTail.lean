import CVQKD.Gaussian.BetaCancellation
import CVQKD.Gaussian.SectorEnvelope
import CVQKD.Gaussian.BinomialCDF
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Intervals

/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace CVQKD.Gaussian

/-- The literal constant a_n in the manuscript; all subtractions here are real. -/
def aN (n : ℕ) : ℝ := ((n : ℝ) - 1) * ((n : ℝ) - 2)^2 * ((n : ℝ) - 3)
def degreeCoefficient (n j : ℕ) : ℝ := ((n + j - 1).choose j : ℝ)
/-- Equation (pk), with the original negative-binomial coefficients. -/
def degreeProbability (n k : ℕ) (x y : ℝ) : ℝ :=
  (1-x)^n * (1-y)^n * ∑ j ∈ Finset.range (k+1),
    degreeCoefficient n j * degreeCoefficient n (k-j) * x^j * y^(k-j)
/-- Equation (radial), not a renormalised probability density. -/
def radialDensity (n : ℕ) (x y : ℝ) : ℝ :=
  aN n * (x-y)^2 / (2 * (1-x)^4 * (1-y)^4)
def radialSectorDensity (n k : ℕ) (z : ℝ × ℝ) : ℝ :=
  degreeProbability n k z.1 z.2 * radialDensity n z.1 z.2
def unitSquare : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
/-- Exactly the omitted part of the unit square, without double counting. -/
def omittedRegion (η : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ unitSquare | η < z.1 ∨ η < z.2}
def radialTail (n k : ℕ) (η : ℝ) : ℝ :=
  ∫ z in omittedRegion η, radialSectorDensity n k z ∂(volume.prod volume)

def radialMajorant (n k : ℕ) (z : ℝ × ℝ) : ℝ :=
  aN n / 2 * ∑ j ∈ Finset.range (k+1),
    degreeCoefficient n j * degreeCoefficient n (k-j) *
      betaDensity n j z.1 * betaDensity n (k-j) z.2

theorem aN_nonneg {n : ℕ} (hn : 4 ≤ n) : 0 ≤ aN n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold aN
  exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)

@[fun_prop] theorem continuous_radialMajorant (n k : ℕ) :
    Continuous (radialMajorant n k) := by
  unfold radialMajorant
  fun_prop

@[fun_prop] theorem measurable_radialSectorDensity (n k : ℕ) :
    Measurable (radialSectorDensity n k) := by
  unfold radialSectorDensity degreeProbability radialDensity
  fun_prop

/-- Cancellation is proved only inside the domain, where denominators do not vanish. -/
theorem radialSectorDensity_eq {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    radialSectorDensity n k z = (z.1-z.2)^2 * radialMajorant n k z := by
  rcases z with ⟨x,y⟩
  rcases hz with ⟨hx,hy⟩
  have hx0 : 1-x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
  have hy0 : 1-y ≠ 0 := ne_of_gt (sub_pos.mpr hy.2)
  have hxp : (1-x)^n = (1-x)^(n-4) * (1-x)^4 := by
    rw [← pow_add]; congr 1; omega
  have hyp : (1-y)^n = (1-y)^(n-4) * (1-y)^4 := by
    rw [← pow_add]; congr 1; omega
  change degreeProbability n k x y * radialDensity n x y = _
  unfold degreeProbability radialDensity
  calc
    _ = (x-y)^2 * (aN n / 2 * ((1-x)^(n-4) * (1-y)^(n-4) *
        ∑ j ∈ Finset.range (k+1), degreeCoefficient n j * degreeCoefficient n (k-j) * x^j * y^(k-j))) := by
      rw [hxp, hyp]
      field_simp
    _ = _ := by
      unfold radialMajorant betaDensity
      congr 2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem radialMajorant_nonneg {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {z : ℝ × ℝ} (hz : z ∈ unitSquare) : 0 ≤ radialMajorant n k z := by
  unfold radialMajorant
  apply mul_nonneg (div_nonneg (aN_nonneg hn) (by norm_num))
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg (mul_nonneg (by unfold degreeCoefficient; positivity)
    (by unfold degreeCoefficient; positivity)) (betaDensity_nonneg _ _ hz.1.1.le hz.1.2.le))
    (betaDensity_nonneg _ _ hz.2.1.le hz.2.2.le)

theorem radialSectorDensity_bounds {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    0 ≤ radialSectorDensity n k z ∧ radialSectorDensity n k z ≤ radialMajorant n k z := by
  rw [radialSectorDensity_eq hn k hz]
  have hg := radialMajorant_nonneg hn k hz
  have hs : (z.1-z.2)^2 ≤ 1 := by
    rcases hz with ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
    nlinarith [sq_nonneg (z.1-z.2)]
  exact ⟨mul_nonneg (sq_nonneg _) hg, by simpa using mul_le_mul_of_nonneg_right hs hg⟩

private theorem integrableOn_majorant {n k : ℕ} {s : Set (ℝ × ℝ)}
    (hs : s ⊆ unitSquare) : IntegrableOn (radialMajorant n k) s (volume.prod volume) := by
  apply (continuous_radialMajorant n k).integrableOn_Icc.mono_set
    (t := Icc ((0:ℝ),0) (1,1))
  intro z hz
  have h := hs hz
  exact ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩

private theorem measurableSet_omitted (η : ℝ) : MeasurableSet (omittedRegion η) := by
  unfold omittedRegion unitSquare
  exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
    ((measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd))

theorem integrableOn_radialSectorDensity {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ unitSquare) :
    IntegrableOn (radialSectorDensity n k) s (volume.prod volume) := by
  apply (integrableOn_majorant hsub).mono' (measurable_radialSectorDensity n k).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hs] with z hz
  obtain ⟨h0,h1⟩ := radialSectorDensity_bounds hn k (hsub hz)
  simpa only [Real.norm_of_nonneg h0] using h1

private theorem setIntegral_union_le {f : ℝ × ℝ → ℝ} {s t : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hfs : IntegrableOn f s (volume.prod volume)) (hft : IntegrableOn f t (volume.prod volume))
    (h0 : ∀ z ∈ s, 0 ≤ f z) :
    (∫ z in s ∪ t, f z ∂(volume.prod volume)) ≤
      (∫ z in s, f z ∂(volume.prod volume)) + ∫ z in t, f z ∂(volume.prod volume) := by
  rw [← sdiff_union_self, setIntegral_union disjoint_sdiff_self_left ht (hfs.mono_set sdiff_subset) hft]
  apply add_le_add _ le_rfl
  exact setIntegral_mono_set hfs
    ((ae_restrict_mem hs).mono (fun z hz => h0 z hz))
    (Eventually.of_forall (fun z hz => hz.1))

private theorem integral_majorant_rectangle (n k : ℕ) {a b : ℝ}
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (∫ z in Ioo a 1 ×ˢ Ioo b 1, radialMajorant n k z ∂(volume.prod volume)) =
      aN n / 2 * ∑ j ∈ Finset.range (k+1),
        degreeCoefficient n j * degreeCoefficient n (k-j) * betaTail n j a * betaTail n (k-j) b := by
  have hi (j : ℕ) : IntegrableOn
      (fun z : ℝ × ℝ => degreeCoefficient n j * degreeCoefficient n (k-j) *
        betaDensity n j z.1 * betaDensity n (k-j) z.2)
      (Ioo a 1 ×ˢ Ioo b 1) (volume.prod volume) := by
    have hc : Continuous (fun z : ℝ × ℝ => degreeCoefficient n j * degreeCoefficient n (k-j) *
        betaDensity n j z.1 * betaDensity n (k-j) z.2) := by fun_prop
    apply hc.integrableOn_Icc.mono_set (t := Icc (a,b) (1,1))
    intro z hz
    exact ⟨⟨hz.1.1.le,hz.2.1.le⟩,⟨hz.1.2.le,hz.2.2.le⟩⟩
  unfold radialMajorant
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = (degreeCoefficient n j * degreeCoefficient n (k-j)) *
        ∫ z in Ioo a 1 ×ˢ Ioo b 1, betaDensity n j z.1 * betaDensity n (k-j) z.2
          ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by ring)
    _ = _ := by
      rw [setIntegral_prod_mul, ← betaTail_eq_integral_Ioo _ _ ha, ← betaTail_eq_integral_Ioo _ _ hb]
      ring

private theorem rectangle_tail_reflect (n k : ℕ) (η : ℝ) :
    (∑ j ∈ Finset.range (k+1), degreeCoefficient n j * degreeCoefficient n (k-j) *
      betaIntegral n j * betaTail n (k-j) η) =
    ∑ j ∈ Finset.range (k+1), degreeCoefficient n j * degreeCoefficient n (k-j) *
      betaTail n j η * betaIntegral n (k-j) := by
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  have h1 : k+1-1-j = k-j := by omega
  have h2 : k-(k-j) = j := Nat.sub_sub_self hjk
  simp only [h1,h2]
  ring

/-- Union bound and the genuine double integral of the literal density.
No matrix-element or resolution premise is used for this scalar estimate. -/
theorem radialTail_le_beta_products {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    radialTail n k η ≤ aN n * ∑ j ∈ Finset.range (k+1),
      degreeCoefficient n j * degreeCoefficient n (k-j) * betaTail n j η * betaIntegral n (k-j) := by
  let s : Set (ℝ × ℝ) := Ioo η 1 ×ˢ Ioo 0 1
  let t : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo η 1
  have hs : s ⊆ unitSquare := fun z hz => ⟨⟨hη0.trans hz.1.1,hz.1.2⟩,hz.2⟩
  have ht : t ⊆ unitSquare := fun z hz => ⟨hz.1,⟨hη0.trans hz.2.1,hz.2.2⟩⟩
  have he : omittedRegion η = s ∪ t := by
    ext z
    simp only [omittedRegion, unitSquare, s,t, mem_ofPred_eq, mem_prod, mem_Ioo, mem_union]
    constructor
    · rintro ⟨⟨hx,hy⟩,h | h⟩
      · exact Or.inl ⟨⟨h,hx.2⟩,hy⟩
      · exact Or.inr ⟨hx,⟨h,hy.2⟩⟩
    · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
      · exact ⟨⟨⟨hη0.trans hx.1,hx.2⟩,hy⟩,Or.inl hx.1⟩
      · exact ⟨⟨hx,⟨hη0.trans hy.1,hy.2⟩⟩,Or.inr hy.1⟩
  have hu : omittedRegion η ⊆ unitSquare := fun _ hz => hz.1
  calc
    radialTail n k η ≤ ∫ z in omittedRegion η, radialMajorant n k z ∂(volume.prod volume) := by
      apply setIntegral_mono_on (integrableOn_radialSectorDensity hn k (measurableSet_omitted η) hu)
        (integrableOn_majorant hu) (measurableSet_omitted η)
      exact fun z hz => (radialSectorDensity_bounds hn k (hu hz)).2
    _ ≤ (∫ z in s, radialMajorant n k z ∂(volume.prod volume)) +
        ∫ z in t, radialMajorant n k z ∂(volume.prod volume) := by
      rw [he]
      exact setIntegral_union_le (measurableSet_Ioo.prod measurableSet_Ioo)
        (measurableSet_Ioo.prod measurableSet_Ioo) (integrableOn_majorant hs)
        (integrableOn_majorant ht) (fun z hz => radialMajorant_nonneg hn k (hs hz))
    _ = _ := by
      dsimp only [s,t]
      rw [integral_majorant_rectangle n k hη1.le (by norm_num),
        integral_majorant_rectangle n k (by norm_num) hη1.le]
      change aN n / 2 * (∑ j ∈ Finset.range (k+1), degreeCoefficient n j * degreeCoefficient n (k-j) *
          betaTail n j η * betaIntegral n (k-j)) +
        aN n / 2 * (∑ j ∈ Finset.range (k+1), degreeCoefficient n j * degreeCoefficient n (k-j) *
          betaIntegral n j * betaTail n (k-j) η) = _
      rw [rectangle_tail_reflect]
      ring

private theorem beta_product_cancel {n : ℕ} (hn : 4 ≤ n) (j l : ℕ) (η : ℝ) :
    aN n * (degreeCoefficient n j * degreeCoefficient n l * betaTail n j η * betaIntegral n l) =
      sectorWeight n j l * betaSurvival n j η := by
  have hj : betaTail n j η = betaSurvival n j η * betaIntegral n j := by
    unfold betaSurvival
    rw [div_mul_cancel₀ _ (ne_of_gt (betaIntegral_pos hn j))]
  rw [hj]
  calc
    _ = aN n * (degreeCoefficient n j * betaIntegral n j) *
        (degreeCoefficient n l * betaIntegral n l) * betaSurvival n j η := by ring
    _ = _ := by
      unfold degreeCoefficient
      rw [choose_mul_betaIntegral hn j, choose_mul_betaIntegral hn l]
      have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (n : ℝ)-1 ≠ 0 := by linarith
      have h2 : (n : ℝ)-2 ≠ 0 := by linarith
      have h3 : (n : ℝ)-3 ≠ 0 := by linarith
      unfold aN sectorWeight
      field_simp

/-- The scalar integral inequality in equation (sector-tail), with the exact
beta normalization and no assumed coherent-state resolution. -/
theorem radialTail_le_sectorTail {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    radialTail n k η ≤ ∑ j ∈ Finset.range (k+1),
      sectorWeight n j (k-j) * betaSurvival n j η := by
  apply (radialTail_le_beta_products hn k hη0 hη1).trans_eq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => beta_product_cancel hn j (k-j) η)

/-- The complete radial-tail estimate for every n≥4, k≤K and 0<η<1. -/
theorem radialTail_le_betaError {n k K : ℕ} (hn : 4 ≤ n) (hk : k ≤ K)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    radialTail n k η ≤ Bnk n K * (1 - regularizedBeta n K η) := by
  rw [← betaSurvival_eq_one_sub_regularizedBeta hn K η]
  exact (radialTail_le_sectorTail hn k hη0 hη1).trans
    (sector_sum_le_Bnk hn hk hη0.le hη1.le)

/-- The same full radial bound evaluated by the existing binomial probability
measure, with N=n+K−3 and the inclusive event r≤K. -/
theorem radialTail_le_binomialError {n k K : ℕ} (hn : 4 ≤ n) (hk : k ≤ K)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    radialTail n k η ≤ Bnk n K *
      (ProbabilityTheory.binomial (n+K-3) ⟨η,⟨hη0.le,hη1.le⟩⟩).real (Iic K) := by
  rw [← one_sub_regularizedBeta_eq_binomial_cdf hn K hη0.le hη1.le]
  exact radialTail_le_betaError hn hk hη0 hη1

/-- Integrability and positivity of the literal omitted radial density are
proved conclusions, not extra analytic premises of the tail estimate. -/
theorem radialTail_integrable_nonneg {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    IntegrableOn (radialSectorDensity n k) (omittedRegion η) (volume.prod volume) ∧
      0 ≤ radialTail n k η := by
  refine ⟨integrableOn_radialSectorDensity hn k (measurableSet_omitted η) (fun _ hz => hz.1), ?_⟩
  exact setIntegral_nonneg (measurableSet_omitted η)
    (fun z hz => (radialSectorDensity_bounds hn k hz.1).1)

/-- The manuscript's literal [0,1)^2\[0,η]^2 omitted-domain integral. -/
def radialOmittedIntegral (n k : ℕ) (η : ℝ) : ℝ :=
  ∫ z in (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) \ (Icc 0 η ×ˢ Icc 0 η),
    radialSectorDensity n k z ∂(volume.prod volume)

private theorem manuscript_omitted_ae_eq (η : ℝ) :
    ((Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) \ (Icc 0 η ×ˢ Icc 0 η)) =ᵐ[volume.prod volume]
      omittedRegion η := by
  have hsq := Measure.set_prod_ae_eq
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ioo_ae_eq_Ico (a := (0:ℝ)) (b := 1)) (Ioo_ae_eq_Ico (a := (0:ℝ)) (b := 1))
  filter_upwards [hsq] with z hz
  apply propext
  change (z ∈ (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) ∧ z ∉ Icc 0 η ×ˢ Icc 0 η) ↔
    (z ∈ unitSquare ∧ (η < z.1 ∨ η < z.2))
  constructor
  · rintro ⟨hco, hout⟩
    have hop : z ∈ unitSquare := (show z ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 from hz.mpr hco)
    refine ⟨hop, ?_⟩
    by_contra h
    push Not at h
    exact hout ⟨⟨hco.1.1,h.1⟩,⟨hco.2.1,h.2⟩⟩
  · rintro ⟨hop,hout⟩
    refine ⟨hz.mp hop, ?_⟩
    intro hin
    rcases hout with h | h
    · exact (not_lt_of_ge hin.1.2) h
    · exact (not_lt_of_ge hin.2.2) h

/-- Open/half-open square conventions differ only on a proved null boundary. -/
theorem radialOmittedIntegral_eq_radialTail (n k : ℕ) (η : ℝ) :
    radialOmittedIntegral n k η = radialTail n k η :=
  setIntegral_congr_set (manuscript_omitted_ae_eq η)

/-- The literal manuscript omitted integral is genuinely integrable. -/
theorem radialOmittedIntegral_integrable {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    IntegrableOn (radialSectorDensity n k)
      ((Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) \ (Icc 0 η ×ˢ Icc 0 η)) (volume.prod volume) := by
  exact (radialTail_integrable_nonneg hn k η).1.congr_set_ae (manuscript_omitted_ae_eq η)

/-- The exact manuscript scalar radial tail, for all requested parameters,
with the actual normalized beta integral and original B_{n,K}. -/
theorem scalar_radial_tail {n k K : ℕ} (hn : 4 ≤ n) (hk : k ≤ K)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    radialOmittedIntegral n k η ≤ Bnk n K * (1 - regularizedBeta n K η) := by
  rw [radialOmittedIntegral_eq_radialTail]
  exact radialTail_le_betaError hn hk hη0 hη1

end CVQKD.Gaussian
