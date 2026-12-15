import CVQKD.Discrete.Covariance.Warm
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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

def opticalExponent (A B : ℝ) (C z y : ℂ) :=
  -A*‖z‖^2 - B*‖y‖^2 + 2*(conj z * (C*y)).re

theorem optical_diagonal (a b : ℝ) (w z y : ℂ) :
    (squeezedThermalKernel a b w (z,conj y) (z,conj y)).re =
      squeezedThermalCoeffC a b w *
        Real.exp (opticalExponent (1-squeezedThermalCoeffA a b w)
          (1-squeezedThermalCoeffB a b w) (squeezedThermalCoeffZ a b w) z y) := by
  let c := squeezedThermalCoeffZ a b w
  have hn (t : ℂ) : conj t * t = (‖t‖:ℂ)^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have hc : (2:ℂ) * ↑(conj z * (c*y)).re =
      c * conj z * y + conj c * z * conj y := by
    have he := Complex.add_conj (conj z * (c*y))
    push_cast at he
    rw [← he]
    simp only [map_mul,starRingEnd_self_apply]
    ring
  have he : squeezedThermalKernel a b w (z,conj y) (z,conj y) =
      ↑(squeezedThermalCoeffC a b w *
        Real.exp (opticalExponent (1-squeezedThermalCoeffA a b w)
          (1-squeezedThermalCoeffB a b w) c z y)) := by
    rw [squeezedThermalKernel,opticalExponent,Complex.ofReal_mul,Complex.ofReal_exp]
    congr 2
    simp only [starRingEnd_self_apply,RCLike.norm_conj]
    push_cast
    rw [hc,← hn,← hn]
    dsimp only [c]
    ring
  rw [he,Complex.ofReal_re]

def drift (Λ : ParameterMatrix) : ℂ :=
  conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)

def warmZ (Λ : ParameterMatrix) (x : ℝ) :=
  squeezedThermalCoeffZ (warmFirst Λ x) (warmSecond Λ x) (unconditionalSqueezing Λ)

def warmC (Λ : ParameterMatrix) (x : ℝ) :=
  squeezedThermalCoeffC (warmFirst Λ x) (warmSecond Λ x) (unconditionalSqueezing Λ)

def warmA (Λ : ParameterMatrix) (x : ℝ) :=
  1-squeezedThermalCoeffA (warmFirst Λ x) (warmSecond Λ x) (unconditionalSqueezing Λ)

def warmB (Λ : ParameterMatrix) (x : ℝ) :=
  1-squeezedThermalCoeffB (warmFirst Λ x) (warmSecond Λ x) (unconditionalSqueezing Λ)

def windowA (Λ : ParameterMatrix) (x r : ℝ) := warmA Λ x + (r⁻¹-1)
def windowB (Λ : ParameterMatrix) (x r : ℝ) := warmB Λ x + (r⁻¹-1)*‖drift Λ‖^2
def windowZ (Λ : ParameterMatrix) (x r : ℝ) := warmZ Λ x + ↑(r⁻¹-1)*drift Λ

theorem window_exponent (Λ : ParameterMatrix) (x r : ℝ) (z y : ℂ) :
    -(r⁻¹-1) * opticalScore 1 1 z (drift Λ * y) +
      opticalExponent (warmA Λ x) (warmB Λ x) (warmZ Λ x) z y =
      opticalExponent (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r) z y := by
  simp only [opticalExponent,opticalScore,windowA,windowB,windowZ,norm_mul,mul_pow,
    add_mul,mul_add,Complex.add_re]
  rw [mul_assoc (↑(r⁻¹-1) : ℂ), mul_left_comm (conj z) (↑(r⁻¹-1) : ℂ),Complex.re_ofReal_mul]
  ring

end CVQKD.Discrete
