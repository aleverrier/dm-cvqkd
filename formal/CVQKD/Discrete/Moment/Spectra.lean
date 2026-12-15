import CVQKD.Discrete.Moment.Average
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

def filterCost {n : ℕ} (hn : 0 < n) {Λ : ParameterMatrix}
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {R : ℝ} (hR : 0 < R)
    {K : Type*} (d : HilbertBasis K ℂ (Space (Fin n))) : ℝ≥0∞ :=
  ∫⁻ y : Outcome n, ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
    ∑' a, ENNReal.ofReal (‖(bobFilter hn hΛ hR y - bobAmplitude n Λ y) (d a)‖^2)

def weightedSpectrum (p : I → ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (f (p i)) * ENNReal.ofReal (p i)

theorem weightedSpectrum_positive (p : I → ℝ) (f : ℝ → ℝ) :
    weightedSpectrum p f = weightedSpectrum (fun i : {i // 0 < p i} => p i.val) f := by
  refine (Subtype.coe_injective.tsum_eq (f := fun i =>
    ENNReal.ofReal (f (p i)) * ENNReal.ofReal (p i)) ?_).symm
  intro i hi
  by_contra hn
  have hh : ¬ 0 < p i := fun h => hn ⟨⟨i,h⟩,rfl⟩
  exact hi (by simp [ENNReal.ofReal_of_nonpos (not_lt.mp hh)])

variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
include hΛ hn

theorem spectral_majorant [Countable I]
    {K : Type*} (d : HilbertBasis K ℂ (Space (Fin n))) {R : ℝ} (hR : 0 < R)
    {f g : ℝ → ℝ} (h : ResidualBound f g)
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (u : I → CanonicalCopy n)
    (ho : Orthonormal ℂ u) (he : ∀ i, operator (eveMarginal n Λ) (u i) = (p i:ℂ) • u i)
    (ht : HasSum (fun i => p i • rankOneHermitian (u i)) (eveMarginal n Λ))
    (q : J → ℝ) (hq : ∀ j, 0 < q j)
    (hc : ∀ y, ∃ e : J → CanonicalCopy n, Orthonormal ℂ e ∧
      (∀ j, operator (bobConditional n Λ y) (e j) = (q j:ℂ) • e j) ∧
      HasSum (fun j => q j • rankOneHermitian (e j)) (bobConditional n Λ y)) :
    filterCost hn hΛ hR d ≤ weightedSpectrum p (fun z => f (R*z)) + weightedSpectrum q g := by
  obtain ⟨B,b,k,hk,hb,hz⟩ := complete_spectral p u ho ht
  let _ : Countable B := CVQKD.Heterodyne.hilbertBasis_countable b
  have hb' (i : I) : (R • operator (eveMarginal n Λ)) (b (k i)) = ((R * p i:ℝ):ℂ) • b (k i) := by
    rw [smul_apply,hb,he,← Complex.coe_smul,smul_smul,Complex.ofReal_mul]
  have hz' (r : B) (hr : r ∉ Set.range k) : (R • operator (eveMarginal n Λ)) (b r) = 0 := by
    rw [smul_apply,hz r hr,smul_zero]
  have ha := average_rows hΛ hn p u ho he
    (fun i => ENNReal.ofReal (f (R * p i))) (weightedSpectrum q g)
  refine le_trans ?_ ha.le
  unfold filterCost
  apply lintegral_mono_ae
  filter_upwards [bobAmplitude_support hΛ hn hR b] with y hy
  obtain ⟨e,ho',he',ht'⟩ := hc y
  have hpoint := pointwise_majorant (scaled_marginal_positive hΛ hn hR)
    (bobAmplitude n Λ y) d b k hk (fun i => R * p i) (fun i => mul_pos hR (hp i))
    hb' hz' hy (bobAmplitude_density hΛ n y) q hq e ho' he' ht' h
  simp only [hb] at hpoint
  apply mul_le_mul' le_rfl
  exact hpoint

end CVQKD.Discrete
