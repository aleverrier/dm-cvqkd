import CVQKD.Fock.FiniteKernel
import CVQKD.Fock.Spectrum
import CVQKD.Fock.Summability
import CVQKD.Fock.KernelEvaluation
import CVQKD.Gaussian.RadialTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/
noncomputable section
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
namespace CVQKD.Fock
open FockKernelSeries

theorem hasSum_kernelCoeff_self (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    HasSum (kernelCoeff n (A.conjTranspose * A).trace (A.conjTranspose * A).det)
      ((normalizingDeterminant A : ℂ)⁻¹ ^ n) := by
  have hx : ‖(singularSquareX A : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ singularSquareX A from squaredSingularValue_nonneg A 0)]
    exact squaredSingularValue_lt_one A hA 0
  have hy : ‖(singularSquareY A : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ singularSquareY A from squaredSingularValue_nonneg A 1)]
    exact squaredSingularValue_lt_one A hA 1
  rw [trace_conjTranspose_mul_self_singularSquares, det_conjTranspose_mul_self_singularSquares]
  simpa only [normalizingDeterminant, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one] using hasSum_kernelCoeff_roots_of_pos hn hx hy

theorem kernelCoeff_self_re (n k : ℕ) (hn : 0 < n) (A : ParameterMatrix) :
    (kernelCoeff n (A.conjTranspose * A).trace (A.conjTranspose * A).det k).re =
      ∑ j ∈ Finset.range (k + 1), Gaussian.degreeCoefficient n j *
        Gaussian.degreeCoefficient n (k-j) * singularSquareX A ^ j * singularSquareY A ^ (k-j) := by
  rw [trace_conjTranspose_mul_self_singularSquares, det_conjTranspose_mul_self_singularSquares]
  cases n with
  | zero => omega
  | succ d =>
    rw [Complex.ofReal_add, Complex.ofReal_mul, kernelCoeff_eq_binomial_convolution]
    simp only [Complex.re_sum, Gaussian.degreeCoefficient]
    have hj : ∀ j : ℕ, d + 1 + j - 1 = d + j := by omega
    simp only [hj]
    apply Finset.sum_congr rfl
    intro j hj
    norm_cast

/-- The scalar radial probability uses the actual squared singular values. -/
theorem kernelCoeff_self_degreeProbability (n k : ℕ) (hn : 0 < n) (A : ParameterMatrix) :
    normalizingDeterminant A ^ n *
      (kernelCoeff n (A.conjTranspose * A).trace (A.conjTranspose * A).det k).re =
        Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by
  rw [kernelCoeff_self_re n k hn]
  simp only [normalizingDeterminant, mul_pow, Gaussian.degreeProbability]

/-- Pair degree is used only to organize the even physical occupation sectors. -/
def coherentPairDegree {n : ℕ} (d : Occupation (PhysicalModes n)) : ℕ := d.degree / 2

theorem coherentSector_pairDegree (n k : ℕ) (A : ParameterMatrix)
    (d : Occupation (PhysicalModes n)) (hd : coherentPairDegree d ≠ k) :
    coherentSector n k A d = 0 := by
  by_contra h
  have hs := coherentSector_support_degree n k A d h
  apply hd
  unfold coherentPairDegree
  omega

/-- The actual full vector in physical occupation coordinates. -/
def unnormalizedCoherent (n : ℕ) (A : ParameterMatrix) : Space (PhysicalModes n) :=
  ∑' k, coherentSector n k A

/-- The literal positive determinant prefactor `(sqrt det(I-AA†))^n`. -/
def coherentPrefactor (n : ℕ) (A : ParameterMatrix) : ℝ :=
  (Real.sqrt (normalizingDeterminant A)) ^ n

def normalizedCoherent (n : ℕ) (A : ParameterMatrix) : Space (PhysicalModes n) :=
  coherentPrefactor n A • unnormalizedCoherent n A


theorem hasSum_coherentSector_norm_sq (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    HasSum (fun k => ‖coherentSector n k A‖ ^ 2) ((normalizingDeterminant A)⁻¹ ^ n) := by
  have h := Complex.hasSum_re (hasSum_kernelCoeff_self n hn A hA)
  have hcoeff (k : ℕ) :
      (kernelCoeff n (A.conjTranspose * A).trace (A.conjTranspose * A).det k).re =
        ‖coherentSector n k A‖ ^ 2 := by
    rw [← coherentSector_inner_kernelCoeff]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (coherentSector n k A)).symm
  have hvalue : (((normalizingDeterminant A : ℂ)⁻¹ ^ n)).re =
      (normalizingDeterminant A)⁻¹ ^ n := by norm_cast
  simpa only [hcoeff, hvalue] using h

theorem summable_coherentSector (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) : Summable (coherentSector n · A) :=
  summable_of_occupation_degree coherentPairDegree _ (coherentSector_pairDegree n · A)
    (hasSum_coherentSector_norm_sq n hn A hA).summable

/-- The finite exponential sector sum converges to the actual full vector. -/
theorem hasSum_unnormalizedCoherent (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    HasSum (coherentSector n · A) (unnormalizedCoherent n A) :=
  (summable_coherentSector n hn A hA).hasSum

theorem tendsto_unnormalizedCoherent (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    Tendsto (fun K => ∑ k ∈ Finset.range K, coherentSector n k A) atTop
      (𝓝 (unnormalizedCoherent n A)) :=
  (hasSum_unnormalizedCoherent n hn A hA).tendsto_sum_nat

theorem unnormalizedCoherent_norm_sq (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    ‖unnormalizedCoherent n A‖ ^ 2 = (normalizingDeterminant A)⁻¹ ^ n := by
  rw [unnormalizedCoherent, occupation_tsum_norm_sq coherentPairDegree _
    (coherentSector_pairDegree n · A) (hasSum_coherentSector_norm_sq n hn A hA).summable]
  exact (hasSum_coherentSector_norm_sq n hn A hA).tsum_eq

theorem coherentPrefactor_sq (n : ℕ) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    coherentPrefactor n A ^ 2 = normalizingDeterminant A ^ n := by
  rw [coherentPrefactor, ← pow_mul, mul_comm n 2, pow_mul,
    Real.sq_sqrt (normalizingDeterminant_pos A hA).le]

theorem normalizedCoherent_norm (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) : ‖normalizedCoherent n A‖ = 1 := by
  have hs : ‖normalizedCoherent n A‖ ^ 2 = 1 := by
    rw [normalizedCoherent, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      coherentPrefactor_sq n A hA, unnormalizedCoherent_norm_sq n hn A hA,
      ← mul_pow, mul_inv_cancel₀ (normalizingDeterminant_pos A hA).ne', one_pow]
  nlinarith [norm_nonneg (normalizedCoherent n A)]

/-- Exact physical occupation-degree projection; odd occupations are not reinterpreted. -/
theorem unnormalizedCoherent_degree (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) (k : ℕ) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k)
      (unnormalizedCoherent n A) = coherentSector n k A := by
  classical
  rw [unnormalizedCoherent, ContinuousLinearMap.map_tsum _
    (summable_coherentSector n hn A hA)]
  have hterm (j : ℕ) : occupationProjection
      (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k) (coherentSector n j A) =
        if j = k then coherentSector n k A else 0 := by
    apply lp.ext
    funext d
    by_cases hj : j = k
    · subst j
      simp only [occupationProjection_apply, if_true]
      by_cases hd : d.degree = 2 * k
      · simp [hd]
      · have hz : coherentSector n k A d = 0 := by
          by_contra hz
          exact hd (coherentSector_support_degree n k A d hz)
        simp [hd, hz]
    · simp only [occupationProjection_apply, if_neg hj, lp.coeFn_zero, Pi.zero_apply]
      by_cases hd : d.degree = 2 * k
      · have hz : coherentSector n j A d = 0 := by
          by_contra hz
          have hs := coherentSector_support_degree n j A d hz
          omega
        simp [hd, hz]
      · simp [hd]
  simp_rw [hterm]
  exact tsum_ite_eq k (fun _ => coherentSector n k A)

theorem normalizedCoherent_degree_norm_sq (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) (k : ℕ) :
    ‖occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k)
      (normalizedCoherent n A)‖ ^ 2 =
        Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by
  rw [normalizedCoherent, LinearMapClass.map_smul_of_tower,
    unnormalizedCoherent_degree n hn A hA k, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, coherentPrefactor_sq n A hA,
    norm_sq_eq_re_inner (𝕜 := ℂ), coherentSector_inner_kernelCoeff]
  exact kernelCoeff_self_degreeProbability n k hn A


/-- The positive real prefactor is the manuscript's determinant to the n/2 power. -/
theorem coherentPrefactor_eq_det_rpow (n : ℕ) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    coherentPrefactor n A = ((1 - A * A.conjTranspose).det.re) ^ ((n : ℝ) / 2) := by
  rw [det_one_sub_self_mul_conjTranspose, Complex.ofReal_re]
  change (Real.sqrt (normalizingDeterminant A)) ^ n =
    normalizingDeterminant A ^ ((n : ℝ) / 2)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (normalizingDeterminant_pos A hA).le]
  congr 1
  ring

/-- Actual sector overlaps sum to the full physical inner product. -/
theorem unnormalizedCoherent_inner_series (n : ℕ) (hn : 0 < n)
    (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef)
    (hB : (1 - B * B.conjTranspose).PosDef) :
    inner ℂ (unnormalizedCoherent n A) (unnormalizedCoherent n B) =
      ∑' k, inner ℂ (coherentSector n k A) (coherentSector n k B) := by
  let v : ∀ k, occupationDegreeSubspace (@coherentPairDegree n) k :=
    fun k => ⟨coherentSector n k A, coherentSector_pairDegree n k A⟩
  let w : ∀ k, occupationDegreeSubspace (@coherentPairDegree n) k :=
    fun k => ⟨coherentSector n k B, coherentSector_pairDegree n k B⟩
  let f := sectorSeries v (hasSum_coherentSector_norm_sq n hn A hA).summable
  let g := sectorSeries w (hasSum_coherentSector_norm_sq n hn B hB).summable
  have h := (occupationDegreeSubspace_orthogonal (@coherentPairDegree n)).linearIsometry.inner_map_map f g
  exact h

/-- Convergence of the mixed scalar kernel follows from the two actual Fock vectors. -/
theorem summable_mixed_kernelCoeff (n : ℕ) (hn : 0 < n)
    (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef)
    (hB : (1 - B * B.conjTranspose).PosDef) :
    Summable (kernelCoeff n (A.conjTranspose * B).trace (A.conjTranspose * B).det) := by
  let v : ∀ k, occupationDegreeSubspace (@coherentPairDegree n) k :=
    fun k => ⟨coherentSector n k A, coherentSector_pairDegree n k A⟩
  let w : ∀ k, occupationDegreeSubspace (@coherentPairDegree n) k :=
    fun k => ⟨coherentSector n k B, coherentSector_pairDegree n k B⟩
  let f := sectorSeries v (hasSum_coherentSector_norm_sq n hn A hA).summable
  let g := sectorSeries w (hasSum_coherentSector_norm_sq n hn B hB).summable
  have h := lp.summable_inner (𝕜 := ℂ) f g
  change Summable (fun k => inner ℂ (coherentSector n k A) (coherentSector n k B)) at h
  simpa only [coherentSector_inner_kernelCoeff] using h

private theorem determinant_one_sub (A : ParameterMatrix) :
    (1 - A).det = 1 - A.trace + A.det := by
  have h := Matrix.eval_charpoly A 1
  rw [Matrix.charpoly_fin_two] at h
  simpa using h.symm

/-- The full unnormalised mixed determinant kernel, from physical Hilbert convergence. -/
theorem unnormalizedCoherent_inner (n : ℕ) (hn : 0 < n)
    (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef)
    (hB : (1 - B * B.conjTranspose).PosDef) :
    inner ℂ (unnormalizedCoherent n A) (unnormalizedCoherent n B) =
      (1 - A.conjTranspose * B).det⁻¹ ^ n := by
  rw [unnormalizedCoherent_inner_series n hn A B hA hB]
  simp_rw [coherentSector_inner_kernelCoeff]
  rw [tsum_kernelCoeff_eq (summable_mixed_kernelCoeff n hn A B hA hB),
    determinant_one_sub]

/-- Exact normalized mixed kernel with positive real determinant prefactors. -/
theorem normalizedCoherent_inner (n : ℕ) (hn : 0 < n)
    (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef)
    (hB : (1 - B * B.conjTranspose).PosDef) :
    inner ℂ (normalizedCoherent n A) (normalizedCoherent n B) =
      ((coherentPrefactor n A * coherentPrefactor n B : ℝ) : ℂ) *
        (1 - A.conjTranspose * B).det⁻¹ ^ n := by
  simp only [normalizedCoherent, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
    unnormalizedCoherent_inner n hn A B hA hB, Complex.ofReal_mul]
  change (coherentPrefactor n B : ℂ) * ((coherentPrefactor n A : ℂ) *
    (1 - A.conjTranspose * B).det⁻¹ ^ n) =
    ((coherentPrefactor n A : ℂ) * (coherentPrefactor n B : ℂ)) *
      (1 - A.conjTranspose * B).det⁻¹ ^ n
  ring

/-- Unit phases fix the physical Gram operator. -/
theorem phase_self_mul_conjTranspose (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    (z • A) * (z • A).conjTranspose = A * A.conjTranspose := by
  have hzz : star z * z = 1 := by
    change (starRingEnd ℂ z) * z = 1
    rw [mul_comm, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq, hz]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hzz, one_smul]

theorem phase_mem_domain (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    (1 - (z • A) * (z • A).conjTranspose).PosDef := by
  rwa [phase_self_mul_conjTranspose A z hz]

theorem normalizingDeterminant_phase (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    normalizingDeterminant (z • A) = normalizingDeterminant A := by
  have h := det_one_sub_self_mul_conjTranspose (z • A)
  rw [phase_self_mul_conjTranspose A z hz, det_one_sub_self_mul_conjTranspose A] at h
  exact Complex.ofReal_injective h.symm

theorem coherentPrefactor_phase (n : ℕ) (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    coherentPrefactor n (z • A) = coherentPrefactor n A := by
  simp only [coherentPrefactor, normalizingDeterminant_phase A z hz]

/-- Exact phase covariance of the normalized physical degree projection. -/
theorem normalizedCoherent_degree_phase (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k)
      (normalizedCoherent n (z • A)) =
        z ^ k • occupationProjection
          (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k) (normalizedCoherent n A) := by
  simp only [normalizedCoherent]
  rw [LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower,
    unnormalizedCoherent_degree n hn (z • A) (phase_mem_domain A z hz hA) k,
    unnormalizedCoherent_degree n hn A hA k, coherentPrefactor_phase n A z hz,
    coherentSector_phase]
  exact smul_comm (coherentPrefactor n A) (z ^ k) (coherentSector n k A)

/-- Full phase family as the convergent sum of actual even-degree components. -/
theorem normalizedCoherent_phase_series (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) (z : ℂ) (hz : ‖z‖ = 1) :
    HasSum (fun k => z ^ k • (coherentPrefactor n A • coherentSector n k A))
      (normalizedCoherent n (z • A)) := by
  have h := (summable_coherentSector n hn (z • A)
    (phase_mem_domain A z hz hA)).hasSum.const_smul (coherentPrefactor n A)
  change HasSum (fun k => coherentPrefactor n A • coherentSector n k (z • A))
    (coherentPrefactor n A • unnormalizedCoherent n (z • A)) at h
  have ht : coherentPrefactor n A • unnormalizedCoherent n (z • A) =
      normalizedCoherent n (z • A) := by
    rw [normalizedCoherent, coherentPrefactor_phase n A z hz]
  rw [ht] at h
  convert h using 1
  funext k
  rw [coherentSector_phase]
  exact (smul_comm (coherentPrefactor n A) (z ^ k) (coherentSector n k A)).symm

end CVQKD.Fock
