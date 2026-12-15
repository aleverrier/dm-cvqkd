import CVQKD.Discrete.Assembly.Rotate
import CVQKD.Discrete.Assembly.Order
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

abbrev Wave (n : ℕ) := Outcome n → Space (Fin n) →L[ℂ] CanonicalCopy n

def bobFactor (Λ : ParameterMatrix) (y : Outcome n) : ℂ :=
  (Real.sqrt (Real.pi^n * gaussianDensity n (bobVariance Λ) y) : ℂ)

def originalWave (n : ℕ) (Λ : ParameterMatrix) : Wave n :=
  fun y => bobFactor Λ y • bobAmplitude n Λ y

def filteredWave (n : ℕ) (R : ℝ) (Λ : ParameterMatrix) : Wave n :=
  fun y => bobFactor Λ y •
    if h : (R • operator (eveMarginal n Λ)).IsPositive then
      jointAmplitude h (bobAmplitude n Λ y) else 0

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
  {R : ℝ} (hR : 0 < R)

theorem bobFactor_rot (Λ : ParameterMatrix) (y : Outcome n) (U : ModeUnitary n) :
    bobFactor Λ (outcomeAction n U y) = bobFactor Λ y := by
  simp only [bobFactor,gaussianDensity,(outcomeAction n U).norm_map]

include hΛ in
theorem bobFactor_norm (y : Outcome n) :
    ‖bobFactor Λ y‖^2 = Real.pi^n * gaussianDensity n (bobVariance Λ) y := by
  rw [bobFactor,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (finiteCopyBobNormalization_pos n Λ hΛ y).le]

include hΛ in
theorem bobFactor_le (y : Outcome n) : ‖bobFactor Λ y‖^2 ≤ 1 := by
  have hb := bobVariance_one_le Λ hΛ
  have hp := lt_of_lt_of_le zero_lt_one hb
  have he : Real.exp (-‖y‖ ^ 2 / bobVariance Λ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hp.le)
  rw [bobFactor_norm hΛ,gaussianDensity,mul_pow,← mul_assoc,← div_eq_mul_inv]
  apply mul_le_one₀ _ (Real.exp_pos _).le he
  exact (div_le_one (by positivity)).mpr
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))

include hΛ in
theorem original_row (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (r : Words n m) (y : Outcome n) :
    rotatedRow L U (originalWave n Λ) r y = sampleVector L U (componentVector n Λ) r y := by
  have hp : bobFactor Λ y ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (finiteCopyBobNormalization_pos n Λ hΛ y)).ne'
  rw [rotatedRow,originalWave,smul_apply,bobFactor_rot,normalized_sample]
  exact smul_inv_smul₀ hp _

omit [Fintype J] in
include hΛ hn hR in
theorem filtered_row (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
    (j : J) (r : Words n m) (y : Outcome n) :
    rotatedRow L (U j) (filteredWave n R Λ) r y =
      bobFactor Λ y • filteredSample hΛ hn hR L U y j r := by
  rw [rotatedRow,filteredWave,dif_pos (scaled_marginal_positive hΛ hn hR),
    smul_apply,bobFactor_rot]
  rfl

end CVQKD.Discrete
