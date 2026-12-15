import CVQKD.Components.OneModeThermal
import CVQKD.Components.ParameterBounds
import CVQKD.Components.ClassicalDefinitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! Scalar thermal probability and entropy. All sampled indices belong to the
strictly positive support. No operator entropy or spectral assertion occurs. -/
noncomputable section
namespace CVQKD.Parallel.Probability
open scoped BigOperators
open CVQKD.Components

/-- The occupied scalar support; zero-weight indices are not sampled. -/
def ThermalSupport (r : ℝ) := {k : ℕ // 0 < thermalWeight r k}

/-- Natural-log surprisal, defined only on the strictly positive support. -/
def thermalSurprisal (r : ℝ) (k : ThermalSupport r) : ℝ :=
  -Real.log (thermalWeight r k.val)

/-- Entropy expression in nats, with its literal zero-ratio value. -/
def thermalEntropy (r : ℝ) : ℝ :=
  -Real.log (1 - r) - r * Real.log r / (1 - r)

@[simp] theorem thermalEntropy_zero : thermalEntropy 0 = 0 := by
  simp [thermalEntropy]

theorem thermalEntropy_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ thermalEntropy r := by
  have hfirst : Real.log (1 - r) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.mpr hr1.le) (by linarith)
  have hsecond : r * Real.log r / (1 - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hr0 (Real.log_nonpos hr0 hr1.le))
      (sub_nonneg.mpr hr1.le)
  dsimp [thermalEntropy]
  linarith

@[simp] theorem thermalWeight_zero_ratio (k : ℕ) :
    thermalWeight 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [thermalWeight]

theorem thermalSupport_vacuum (k : ThermalSupport 0) : k.val = 0 := by
  by_contra hk
  have h := k.property
  simp [thermalWeight_zero_ratio, hk] at h

@[simp] theorem thermalSurprisal_vacuum (k : ThermalSupport 0) :
    thermalSurprisal 0 k = 0 := by
  simp [thermalSurprisal, thermalSupport_vacuum k, thermalWeight]

theorem thermalWeight_summable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (thermalWeight r) := (thermalWeight_hasSum hr0 hr1).summable

theorem thermalWeight_support_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ThermalSupport r => thermalWeight r k.val) 1 := by
  apply (hasSum_subtype_iff_of_support_subset ?_).mpr (thermalWeight_hasSum hr0 hr1)
  intro k hk
  exact lt_of_le_of_ne (thermalWeight_nonneg hr0 hr1 k) (Ne.symm hk)

theorem thermalWeight_firstMoment_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => thermalWeight r k * k) (r / (1 - r)) := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (1 - r)
  convert! h using 1
  · ext k
    simp only [thermalWeight]
    ring
  · field_simp [(sub_pos.mpr hr1).ne']

theorem thermalWeight_surprisal_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    thermalWeight r k * (-Real.log (thermalWeight r k)) =
      (-Real.log (1 - r)) * thermalWeight r k -
        Real.log r * (thermalWeight r k * k) := by
  rw [thermalWeight, Real.log_mul (sub_pos.mpr hr1).ne' (pow_pos hr0 k).ne',
    Real.log_pow]
  ring

/-- Absolutely summable entropy terms, proved from the geometric first moment. -/
theorem thermalEntropy_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => thermalWeight r k * (-Real.log (thermalWeight r k)))
      (thermalEntropy r) := by
  rcases eq_or_lt_of_le hr0 with hr | hr
  · subst r
    convert! (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0) using 1
    · ext k
      by_cases hk : k = 0 <;> simp [thermalWeight_zero_ratio, hk]
    · simp
  · have h := ((thermalWeight_hasSum hr0 hr1).mul_left (-Real.log (1 - r))).sub
        ((thermalWeight_firstMoment_hasSum hr0 hr1).mul_left (Real.log r))
    convert! h using 1
    · ext k
      exact thermalWeight_surprisal_eq hr hr1 k
    · dsimp [thermalEntropy]
      ring

/-- Entropy identity on the actual sampled support, including the vacuum. -/
theorem thermalEntropy_support_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ThermalSupport r => thermalWeight r k.val * thermalSurprisal r k)
      (thermalEntropy r) := by
  apply (hasSum_subtype_iff_of_support_subset ?_).mpr (thermalEntropy_hasSum hr0 hr1)
  intro k hk
  by_contra hp
  have hz : thermalWeight r k = 0 :=
    le_antisymm (not_lt.mp hp) (thermalWeight_nonneg hr0 hr1 k)
  exact hk (by simp [hz])

/-- The manuscript bosonic entropy expression, in nats. -/
def bosonicEntropyNats (N : ℝ) : ℝ :=
  (N + 1) * Real.log (N + 1) - N * Real.log N

@[simp] theorem bosonicEntropyNats_zero : bosonicEntropyNats 0 = 0 := by
  simp [bosonicEntropyNats]

/-- Purely scalar identity; this does not identify any operator entropy. -/
theorem thermalEntropy_eq_bosonic {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    thermalEntropy r = bosonicEntropyNats (r / (1 - r)) := by
  rcases eq_or_lt_of_le hr0 with hr | hr
  · subst r
    simp
  · have hd : 0 < 1 - r := sub_pos.mpr hr1
    have hplus : r / (1 - r) + 1 = 1 / (1 - r) := by field_simp; ring
    simp only [thermalEntropy, bosonicEntropyNats, hplus,
      Real.log_div hr.ne' hd.ne', Real.log_div one_ne_zero hd.ne', Real.log_one]
    field_simp; ring

theorem thermalRatio_mem_unit {ν : ℝ} (hν : 1 ≤ ν) :
    0 ≤ thermalRatio ν ∧ thermalRatio ν < 1 := by
  have hd : 0 < ν + 1 := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hν) hd.le
  · exact (div_lt_one hd).mpr (by linarith)

/-- Exact covariance-parameter entropy expression, including ν = 1. -/
theorem thermalEntropy_thermalRatio {ν : ℝ} (hν : 1 ≤ ν) :
    thermalEntropy (thermalRatio ν) = bosonicEntropyNats ((ν - 1) / 2) := by
  have hr := thermalRatio_mem_unit hν
  rw [thermalEntropy_eq_bosonic hr.1 hr.2]
  congr 1
  dsimp [thermalRatio]
  have hd : ν + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Scalar entropy difference in bits; no actual quantum entropy is asserted. -/
def covarianceHolevoBits (ν₁ ν₂ νc : ℝ) : ℝ :=
  (bosonicEntropyNats ((ν₁ - 1) / 2) + bosonicEntropyNats ((ν₂ - 1) / 2) -
    bosonicEntropyNats ((νc - 1) / 2)) / Real.log 2

theorem thermalEntropy_difference_eq_covarianceHolevo {ν₁ ν₂ νc : ℝ}
    (h₁ : 1 ≤ ν₁) (h₂ : 1 ≤ ν₂) (hc : 1 ≤ νc) :
    (thermalEntropy (thermalRatio ν₁) + thermalEntropy (thermalRatio ν₂) -
      thermalEntropy (thermalRatio νc)) / Real.log 2 =
      covarianceHolevoBits ν₁ ν₂ νc := by
  rw [thermalEntropy_thermalRatio h₁, thermalEntropy_thermalRatio h₂,
    thermalEntropy_thermalRatio hc]
  rfl

theorem covarianceHolevoBits_swap (ν₁ ν₂ νc : ℝ) :
    covarianceHolevoBits ν₁ ν₂ νc = covarianceHolevoBits ν₂ ν₁ νc := by
  simp only [covarianceHolevoBits, add_comm]

/-- The unsorted covariance pair agrees with the manuscript's sorted pair.
The sign split merely exchanges the two scalar factors. -/
theorem covarianceHolevoBits_sorted (D a b νc : ℝ) :
    covarianceHolevoBits ((D + a - b) / 2) ((D - a + b) / 2) νc =
      covarianceHolevoBits ((D + |a - b|) / 2) ((D - |a - b|) / 2) νc := by
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    congr 1 <;> ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), covarianceHolevoBits_swap]
    congr 1 <;> ring

/-- The literal manuscript covariance Holevo scalar in bits. This definition
has no operator-entropy interpretation in this probability package. -/
def componentCovarianceHolevoBits (Λ : CVQKD.Fock.ParameterMatrix) : ℝ :=
  covarianceHolevoBits
    ((spectralDiscriminant Λ + |quantumA Λ - quantumB Λ|) / 2)
    ((spectralDiscriminant Λ - |quantumA Λ - quantumB Λ|) / 2)
    (symplecticConditional Λ)

/-- Exact scalar entropy-expression agreement for existing covariance ratios,
including zero ratios and either ordering of the two scalar eigenparameters. -/
theorem component_thermalEntropy_difference (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : Λ ∈ CVQKD.Resolution.matrixBall) :
    (thermalEntropy (thermalRatio (symplecticFirst Λ)) +
      thermalEntropy (thermalRatio (symplecticSecond Λ)) -
      thermalEntropy (thermalRatio (symplecticConditional Λ))) / Real.log 2 =
      componentCovarianceHolevoBits Λ := by
  rw [thermalEntropy_difference_eq_covarianceHolevo
    (symplecticFirst_one_le Λ hΛ) (symplecticSecond_one_le Λ hΛ)
    (symplecticConditional_one_le Λ hΛ)]
  exact covarianceHolevoBits_sorted _ _ _ _

/-- The covariance and conditional-Schur conventions give the same scalar ratio. -/
theorem thermalRatio_twice_sub_one {v : ℝ} (hv : v ≠ 0) :
    thermalRatio (2 * v - 1) = 1 - 1 / v := by
  dsimp [thermalRatio]
  field_simp
  ring

theorem thermalEntropy_one_sub_inv {v : ℝ} (hv : 1 ≤ v) :
    thermalEntropy (1 - 1 / v) = bosonicEntropyNats (v - 1) := by
  rw [← thermalRatio_twice_sub_one (by linarith : v ≠ 0),
    thermalEntropy_thermalRatio (by linarith : 1 ≤ 2 * v - 1)]
  congr 1
  ring

/-- The existing conditional covariance expression equals the ratio used by
`conditionalRatio`; this is scalar algebra, independent of its operator proof. -/
theorem thermalRatio_symplecticConditional_eq_schur (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : Λ ∈ CVQKD.Resolution.matrixBall) :
    thermalRatio (symplecticConditional Λ) = 1 - 1 / schurVariance Λ := by
  rw [symplecticConditional_eq_schur]
  exact thermalRatio_twice_sub_one (schurVariance_pos Λ hΛ).ne'

/-- Scalar Holevo agreement in the exact Schur-ratio convention of the original
one-copy conditional thermal weights. -/
theorem component_thermalEntropy_difference_schur (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : Λ ∈ CVQKD.Resolution.matrixBall) :
    (thermalEntropy (thermalRatio (symplecticFirst Λ)) +
      thermalEntropy (thermalRatio (symplecticSecond Λ)) -
      thermalEntropy (1 - 1 / schurVariance Λ)) / Real.log 2 =
      componentCovarianceHolevoBits Λ := by
  rw [← thermalRatio_symplecticConditional_eq_schur Λ hΛ]
  exact component_thermalEntropy_difference Λ hΛ

end CVQKD.Parallel.Probability
