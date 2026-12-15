import CVQKD.Operator.Mixture
import CVQKD.Operator.Ambient
import CVQKD.Operator.FiniteMixture

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ENNReal ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

local instance (n k : ℕ) : ContinuousENorm (pairSector n k →L[ℂ] pairSector n k) := by
  convert! (SeminormedAddGroup.toContinuousENorm (E := (pairSector n k →L[ℂ] pairSector n k))) using 1

/-- The actual normalized projected vector, as an element of the actual finite pair span. -/
def sectorVector (n k : ℕ) (A : ParameterMatrix) : pairSector n k :=
  ⟨normalizedSector n k A, normalizedSector_mem_pairSector n k A⟩

def sectorRankOne (n k : ℕ) (A : ParameterMatrix) : pairSector n k →L[ℂ] pairSector n k :=
  InnerProductSpace.rankOne ℂ (sectorVector n k A) (sectorVector n k A)

/-- Only the finite projected vectors are integrated over the omitted infinite-measure branch. -/
def omittedSectorOperator (n k : ℕ) (η : ℝ) : pairSector n k →L[ℂ] pairSector n k :=
  ∫ A in (truncatedDomain η)ᶜ, sectorRankOne n k A ∂manuscriptMeasure n

theorem continuous_sectorVector (n k : ℕ) : Continuous (sectorVector n k) :=
  (continuous_normalizedSector n k).subtype_mk _

theorem sectorVector_matrixElement (n k : ℕ) (A : ParameterMatrix) (u v : pairSector n k) :
    inner ℂ u (sectorVector n k A) * inner ℂ (sectorVector n k A) v =
      sectorMatrixElement n k k u v A := rfl

theorem integrable_sectorVector_diagonal (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (u : pairSector n k) :
    Integrable (fun A => ‖inner ℂ u (sectorVector n k A)‖ ^ 2) (manuscriptMeasure n) := by
  have h := (integrable_sectorMatrixElement hn k k u u).re
  convert h using 1
  funext A
  change ‖inner ℂ (u : PhysicalSpace n) (normalizedSector n k A)‖ ^ 2 = _
  unfold sectorMatrixElement
  rw [← inner_conj_symm (normalizedSector n k A) (u : PhysicalSpace n),
    Complex.mul_conj]
  change _ = Complex.normSq _
  exact (Complex.normSq_eq_norm_sq _).symm

theorem integrable_sectorVector_norm_sq (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    Integrable (fun A => ‖sectorVector n k A‖ ^ 2) (manuscriptMeasure n) := by
  let b := stdOrthonormalBasis ℂ (pairSector n k)
  have he (A : ParameterMatrix) := b.sum_sq_norm_inner_right (sectorVector n k A)
  simp_rw [← he]
  exact integrable_finsetSum _ (fun i _ => integrable_sectorVector_diagonal n hn k (b i))

theorem integrable_sectorRankOne (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    Integrable (sectorRankOne n k) (manuscriptMeasure n) := by
  have hm := (continuous_sectorVector n k).aestronglyMeasurable (μ := manuscriptMeasure n)
  have hi := integrable_rankOne_of_norm_sq hm (integrable_sectorVector_norm_sq n hn k)
  convert! hi using 1

theorem integral_sectorRankOne_eq_one (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    (∫ A, sectorRankOne n k A ∂manuscriptMeasure n) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hi := inner_rankOne_integral (ψ := sectorVector n k)
    (by convert! integrable_sectorRankOne n hn k using 1) u v
  convert! hi.trans ((finiteSectorResolution n hn k k u v u.property v.property).2) using 1
  simp

theorem integral_truncated_sectorRankOne (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η : ℝ} (hη : η < 1) :
    (∫ A, sectorRankOne n k A ∂truncatedMeasure n η) = sectorCompression n k η := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hi := inner_rankOne_integral (μ := truncatedMeasure n η) (ψ := sectorVector n k)
    (by convert! (integrable_sectorRankOne n hn k).restrict (s := truncatedDomain η) using 1) u v
  convert! hi.trans ?_ using 1
  change _ = inner ℂ u ((pairSector n k).orthogonalProjectionOnto (truncatedOperator n η v))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    truncatedOperator_inner n (by omega) hη]
  apply integral_congr_ae
  filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
  rw [inner_sector_normalizedCoherent n (by omega) k u u.property A hA]
  have hv := congrArg conj (inner_sector_normalizedCoherent n (by omega) k v v.property A hA)
  simp only [inner_conj_symm] at hv
  rw [hv]
  rfl

theorem sectorDefect_eq_omittedSectorOperator (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η : ℝ} (hη : η < 1) : sectorDefect n k η = omittedSectorOperator n k η := by
  have hi := integral_add_compl (μ := manuscriptMeasure n) (measurableSet_truncatedDomain η) (f := sectorRankOne n k) (by convert! integrable_sectorRankOne n hn k using 1)
  rw [integral_sectorRankOne_eq_one n hn k] at hi
  change (∫ A, sectorRankOne n k A ∂truncatedMeasure n η) + omittedSectorOperator n k η = 1 at hi
  rw [integral_truncated_sectorRankOne n hn k hη] at hi
  unfold sectorDefect
  exact (eq_sub_of_add_eq' hi).symm

theorem sectorDefect_isPositive (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η : ℝ} (hη : η < 1) : (sectorDefect n k η).IsPositive := by
  rw [sectorDefect_eq_omittedSectorOperator n hn k hη]
  exact isPositive_rankOne_integral (integrable_sectorRankOne n hn k).restrict

theorem sectorDefect_trace_eq_omitted_integral (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η : ℝ} (hη : η < 1) :
    (LinearMap.trace ℂ (pairSector n k) (sectorDefect n k η).toLinearMap).re =
      ∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2 ∂manuscriptMeasure n := by
  rw [sectorDefect_eq_omittedSectorOperator n hn k hη]
  exact finiteTrace_rankOne_integral (integrable_sectorRankOne n hn k).restrict

/-- Exact full complex trace, including the proved zero imaginary part. -/
theorem sectorDefect_trace_eq_omitted_integral_complex (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η : ℝ} (hη : η < 1) :
    LinearMap.trace ℂ (pairSector n k) (sectorDefect n k η).toLinearMap =
      ((∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2 ∂manuscriptMeasure n : ℝ) : ℂ) := by
  rw [sectorDefect_eq_omittedSectorOperator n hn k hη]
  exact finiteTrace_rankOne_integral_complex (integrable_sectorRankOne n hn k).restrict

/-- Cauchy--Schwarz applied to the actual omitted positive mixture converts the
omitted sector trace bound into the needed finite-sector quadratic-form bound. -/
theorem sector_lower_bound_of_omitted_norm_le (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η e : ℝ} (hη : η < 1)
    (he : (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2 ∂manuscriptMeasure n) ≤ e)
    (u : PhysicalSpace n) (hu : u ∈ pairSector n k) :
    (1 - e) * ‖u‖ ^ 2 ≤ (inner ℂ u (truncatedOperator n η u)).re := by
  let v : pairSector n k := ⟨u, hu⟩
  have hd := diagonal_rankOne_integral (μ := (manuscriptMeasure n).restrict (truncatedDomain η)ᶜ)
    (ψ := sectorVector n k)
    (by convert! (integrable_sectorRankOne n hn k).restrict (s := (truncatedDomain η)ᶜ) using 1) v
  have hbound : (∫ A in (truncatedDomain η)ᶜ,
      ‖inner ℂ v (sectorVector n k A)‖ ^ 2 ∂manuscriptMeasure n) ≤ ‖u‖ ^ 2 * e := by
    calc
      _ ≤ ∫ A in (truncatedDomain η)ᶜ, ‖u‖ ^ 2 * ‖sectorVector n k A‖ ^ 2 ∂manuscriptMeasure n := by
        apply integral_mono_ae (integrable_sectorVector_diagonal n hn k v).restrict
          ((integrable_sectorVector_norm_sq n hn k).restrict.const_mul _)
        filter_upwards with A
        have h := norm_inner_le_norm (𝕜 := ℂ) v (sectorVector n k A)
        have hsq := pow_le_pow_left₀ (norm_nonneg (inner ℂ v (sectorVector n k A))) h 2
        rw [mul_pow] at hsq
        convert! hsq using 1
      _ = ‖u‖ ^ 2 * ∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2 ∂manuscriptMeasure n := by
        rw [integral_const_mul]
        rfl
      _ ≤ ‖u‖ ^ 2 * e := mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have hd' : (inner ℂ v (sectorDefect n k η v)).re ≤ ‖u‖ ^ 2 * e := by
    rw [sectorDefect_eq_omittedSectorOperator n hn k hη]
    convert! hd.trans_le hbound using 1
  have hvalue : (inner ℂ v (sectorDefect n k η v)).re =
      ‖u‖ ^ 2 - (inner ℂ u (truncatedOperator n η u)).re := by
    change (inner ℂ v (v - (pairSector n k).orthogonalProjectionOnto
      (truncatedOperator n η u))).re = _
    rw [inner_sub_right, Complex.sub_re, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    have hv : (inner ℂ v v).re = ‖u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
    rw [hv]
  rw [hvalue] at hd'
  nlinarith

/-- Exact operator form of the finite-sector defect estimate. -/
theorem sectorDefect_le_smul_one_of_omitted_norm_le (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η e : ℝ} (hη : η < 1)
    (he : (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2 ∂manuscriptMeasure n) ≤ e) :
    sectorDefect n k η ≤ e • (1 : pairSector n k →L[ℂ] pairSector n k) := by
  rw [ContinuousLinearMap.le_def]
  apply ContinuousLinearMap.isPositive_def.mpr
  have hs : (e • (1 : pairSector n k →L[ℂ] pairSector n k)).IsSymmetric := by
    intro x y
    change inner ℂ (e • x) y = inner ℂ x (e • y)
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
      inner_smul_right]
    change (starRingEnd ℂ) (Complex.ofReal e) * inner ℂ x y = Complex.ofReal e * inner ℂ x y
    rw [Complex.conj_ofReal]
  refine ⟨hs.sub (sectorDefect_isPositive n hn k hη).isSymmetric, ?_⟩
  intro v
  have h := sector_lower_bound_of_omitted_norm_le n hn k hη he v v.property
  change 0 ≤ RCLike.re (inner ℂ ((e • (1 : pairSector n k →L[ℂ] pairSector n k) - sectorDefect n k η) v) v)
  rw [inner_re_symm]
  change 0 ≤ (inner ℂ v ((e • (1 : pairSector n k →L[ℂ] pairSector n k) - sectorDefect n k η) v)).re
  change 0 ≤ (inner ℂ v (e • v - (v - (pairSector n k).orthogonalProjectionOnto
    (truncatedOperator n η v)))).re
  rw [inner_sub_right, inner_sub_right]
  simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [inner_smul_right, Complex.sub_re, Complex.sub_re,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hv : (inner ℂ v v).re = ‖(v : PhysicalSpace n)‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (v : PhysicalSpace n)).symm
  simp only [Complex.mul_re]
  rw [hv]
  change 0 ≤ e * ‖(v : PhysicalSpace n)‖ ^ 2 - 0 * (inner ℂ v v).im -
    (‖(v : PhysicalSpace n)‖ ^ 2 - (inner ℂ (v : PhysicalSpace n) (truncatedOperator n η v)).re)
  nlinarith

end CVQKD.Operator
