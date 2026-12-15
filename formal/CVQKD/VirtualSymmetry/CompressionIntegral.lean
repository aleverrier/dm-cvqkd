import CVQKD.VirtualSymmetry.Compression
import CVQKD.TraceClass.PositiveIntegral
import CVQKD.Fock.Separable

/-! Positive density integration for the actual fixed-copy compression.
All operator integrals below are identified in the complete ambient bounded
operators. The source trace class is never assumed complete. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal
open MeasureTheory TopologicalSpace

namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {X H G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Sandwiching is continuous on the ambient bounded-operator space. -/
def ambientSandwichCLM (A : H →L[ℂ] G) :
    (H →L[ℂ] H) →L[ℝ] (G →L[ℂ] G) :=
  (((compL ℂ G H G).flip A.adjoint).comp (compL ℂ H H G A)).restrictScalars ℝ

@[simp] theorem ambientSandwichCLM_apply (A : H →L[ℂ] G) (T : H →L[ℂ] H) :
    ambientSandwichCLM A T = sandwich A T := rfl

/-- The actual sandwich commutes with positive trace-norm density integration. -/
theorem sandwich_densityIntegral [SeparableSpace H] [SeparableSpace G]
    (A : H →L[ℂ] G) {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    sandwichMap A (densityIntegral f μ) =
      densityIntegral (fun x => sandwichMap A (f x)) μ := by
  have hi : Integrable (fun x => sandwichMap A (f x)) μ :=
    (sandwichCLM A).integrable_comp hf
  have hq : ∀ᵐ x ∂μ, Positive (sandwichMap A (f x)) :=
    hp.mono fun _ h => sandwichMap_positive A h
  apply operator_injective
  rw [sandwichMap_operator, densityIntegral_operator hf hp,
    densityIntegral_operator hi hq]
  change ambientSandwichCLM A (∫ x, operator (f x) ∂μ) =
    ∫ x, ambientSandwichCLM A (operator (f x)) ∂μ
  exact ((ambientSandwichCLM A).integral_comp_comm (ambient_integrable hf)).symm

/-- A scalar density multiplying a fixed positive state integrates as expected. -/
theorem densityIntegral_smul_fixed [SeparableSpace H]
    (T : HermitianTC H) (hT : Positive T) {c : X → ℝ}
    (hc : Integrable c μ) (hp : ∀ᵐ x ∂μ, 0 ≤ c x) :
    densityIntegral (fun x => c x • T) μ = (∫ x, c x ∂μ) • T := by
  have hi : Integrable (fun x => c x • T) μ := hc.smul_const T
  apply operator_injective
  rw [densityIntegral_operator hi (hp.mono fun _ h => hT.smul h), map_smul]
  simp only [ambientIntegral, map_smul]
  exact integral_smul_const _ _

/-- Hermitian trace is real on the entire Hermitian trace class. -/
theorem trace_toTC_eq_realTrace (T : HermitianTC H) :
    trace (toTC T) = (realTrace T : ℂ) := by
  obtain ⟨A, B, hA, hB, rfl⟩ := positive_decomposition T
  simp only [map_sub, Complex.ofReal_sub]
  rw [trace_positive (toTC A) hA, trace_positive (toTC B) hB,
    positive_trace A hA, positive_trace B hB]
  rfl

end CVQKD.TraceClass.HermitianTC

namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap
open scoped ComplexConjugate
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem crossMap_add_left (A B C : H →L[ℂ] G) (T : TC H) :
    crossMap (A + B) C T = crossMap A C T + crossMap B C T := by
  apply Subtype.ext
  simp only [crossMap_val, Submodule.coe_add, add_comp]

private theorem crossMap_add_right (A B C : H →L[ℂ] G) (T : TC H) :
    crossMap A (B + C) T = crossMap A B T + crossMap A C T := by
  apply Subtype.ext
  simp only [crossMap_val, Submodule.coe_add, map_add, comp_add]

private theorem crossMap_smul_left (c : ℂ) (A B : H →L[ℂ] G) (T : TC H) :
    crossMap (c • A) B T = c • crossMap A B T := by
  apply Subtype.ext
  simp only [crossMap_val, Submodule.coe_smul, smul_comp]

private theorem crossMap_smul_right (c : ℂ) (A B : H →L[ℂ] G) (T : TC H) :
    crossMap A (c • B) T = conj c • crossMap A B T := by
  apply Subtype.ext
  simp only [crossMap_val, Submodule.coe_smul, map_smulₛₗ, comp_smul]

theorem crossMap_pair (A B : H →L[ℂ] G) (c : ℂ) (T : TC H) :
    crossMap (A + c • B) (A + c • B) T =
      crossMap A A T + conj c • crossMap A B T +
        c • crossMap B A T + (c * conj c) • crossMap B B T := by
  simp only [crossMap_add_left, crossMap_add_right, crossMap_smul_left,
    crossMap_smul_right, smul_add, smul_smul]
  module

/-- Operator-valued complex polarization; off-diagonal blocks remain intact. -/
theorem crossMap_polarization (A B : H →L[ℂ] G) (T : TC H) :
    (4 : ℂ) • crossMap A B T =
      crossMap (A + (1 : ℂ) • B) (A + (1 : ℂ) • B) T -
      crossMap (A + (-1 : ℂ) • B) (A + (-1 : ℂ) • B) T +
      Complex.I • crossMap (A + Complex.I • B) (A + Complex.I • B) T -
      Complex.I • crossMap (A + (-Complex.I) • B) (A + (-Complex.I) • B) T := by
  simp only [crossMap_pair, map_one, map_neg, Complex.conj_I, smul_add, smul_smul]
  match_scalars <;> norm_num [Complex.I_sq]

end CVQKD.TraceClass

namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {X Q H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Explicit real decomposition of the full compression channel. -/
theorem compressionHermitian_eq (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (T : HermitianTC H) :
    compressionHermitian i ζ hζ T =
      sandwichMap i.toContinuousLinearMap.adjoint T +
        realTrace (sandwichMap (copyResidual i) T) • ofPositive ζ hζ := by
  apply operator_injective
  change (compression i ζ (toTC T)).val = _
  rw [compression_apply, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul]
  congr 1
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change trace (toTC (sandwichMap (copyResidual i) T)) • ζ.val =
    (realTrace (sandwichMap (copyResidual i) T) : ℂ) • ζ.val
  rw [trace_toTC_eq_realTrace]

/-- The fixed-copy channel commutes with the full positive density integral. -/
theorem compression_densityIntegral [SeparableSpace H] [SeparableSpace Q]
    (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1)
    {f : X → HermitianTC H} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    compressionCLM i ζ hζ htζ (densityIntegral f μ) =
      densityIntegral (fun x => compressionCLM i ζ hζ htζ (f x)) μ := by
  let A := i.toContinuousLinearMap.adjoint
  let R := copyResidual i
  have hiA : Integrable (fun x => sandwichMap A (f x)) μ :=
    (sandwichCLM A).integrable_comp hf
  have hpA : ∀ᵐ x ∂μ, Positive (sandwichMap A (f x)) :=
    hp.mono fun _ h => sandwichMap_positive A h
  have hiR : Integrable (fun x => sandwichMap R (f x)) μ :=
    (sandwichCLM R).integrable_comp hf
  have hpR : ∀ᵐ x ∂μ, Positive (sandwichMap R (f x)) :=
    hp.mono fun _ h => sandwichMap_positive R h
  have hit : Integrable (fun x => realTrace (sandwichMap R (f x))) μ :=
    traceCLM.integrable_comp hiR
  have hpt : ∀ᵐ x ∂μ, 0 ≤ realTrace (sandwichMap R (f x)) :=
    hpR.mono fun _ h => h.trace_nonneg
  have hposζ : Positive (ofPositive ζ hζ) := hζ
  change compressionHermitian i ζ hζ (densityIntegral f μ) =
    densityIntegral (fun x => compressionHermitian i ζ hζ (f x)) μ
  simp only [compressionHermitian_eq]
  change sandwichMap A (densityIntegral f μ) +
    realTrace (sandwichMap R (densityIntegral f μ)) • ofPositive ζ hζ = _
  rw [sandwich_densityIntegral A hf hp, sandwich_densityIntegral R hf hp,
    densityIntegral_trace hiR hpR,
    densityIntegral_add hiA (hit.smul_const (ofPositive ζ hζ)) hpA
      (hpt.mono fun _ h => hposζ.smul h),
    densityIntegral_smul_fixed (ofPositive ζ hζ) hposζ hit hpt]

/-- Error integrability passes through the channel using the full trace norm. -/
theorem compression_error_integrable
    (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1)
    {f g : X → HermitianTC H} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (he : Integrable (fun x => ‖f x - g x‖) μ) :
    Integrable (fun x => ‖compressionCLM i ζ hζ htζ (f x) -
      compressionCLM i ζ hζ htζ (g x)‖) μ := by
  apply he.mono'
  · exact (((compressionCLM i ζ hζ htζ).continuous.comp_aestronglyMeasurable hf).sub
      ((compressionCLM i ζ hζ htζ).continuous.comp_aestronglyMeasurable hg)).norm
  · exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_norm] using
        compressionCLM_norm_sub_le i ζ hζ htζ (f x) (g x)

/-- No loss factor arises when compressing an integrated approximation error. -/
theorem compression_error_integral_le
    (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1)
    {f g : X → HermitianTC H} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (he : Integrable (fun x => ‖f x - g x‖) μ) :
    (∫ x, ‖compressionCLM i ζ hζ htζ (f x) - compressionCLM i ζ hζ htζ (g x)‖ ∂μ) ≤
      ∫ x, ‖f x - g x‖ ∂μ :=
  integral_mono_ae (compression_error_integrable i ζ hζ htζ hf hg he) he
    (Filter.Eventually.of_forall fun x => compressionCLM_norm_sub_le i ζ hζ htζ (f x) (g x))

/-- The exact global mass is preserved, including subnormalized accepted fields. -/
theorem compression_integral_trace
    (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1)
    (f : X → HermitianTC H) :
    (∫ x, realTrace (compressionCLM i ζ hζ htζ (f x)) ∂μ) =
      ∫ x, realTrace (f x) ∂μ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => compressionHermitian_trace i ζ hζ htζ (f x)

section Retained
variable {L : Type*} [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
/-- Testing a retained register by any two-coordinate slice commutes with the
same compression of its full quantum factor. -/
theorem compressionRetained_pair (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (T : TC (Blocks L H)) (a b : L) (c : ℂ) :
    crossMap (coord a + c • coord b) (coord a + c • coord b)
      (compressionRetained i ζ T) =
    compression i ζ (crossMap (coord a + c • coord b) (coord a + c • coord b) T) := by
  simp only [crossMap_pair, map_add, map_smul]
  change block (compressionRetained i ζ T) a a +
      starRingEnd ℂ c • block (compressionRetained i ζ T) a b +
      c • block (compressionRetained i ζ T) b a +
      (c * starRingEnd ℂ c) • block (compressionRetained i ζ T) b b = _
  simp only [block_compressionRetained]
  rfl

theorem compressionRetainedHermitian_pair (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (T : HermitianTC (Blocks L H)) (a b : L) (c : ℂ) :
    sandwichMap (coord a + c • coord b) (compressionRetainedHermitian i ζ hζ T) =
      compressionHermitian i ζ hζ (sandwichMap (coord a + c • coord b) T) := by
  apply operator_injective
  exact congrArg (fun R : TC Q => R.val) (compressionRetained_pair i ζ (toTC T) a b c)

omit [DecidableEq L] in
/-- Equality of the four slice sandwiches proves equality of every complex
operator block, including coherences in a retained register. -/
theorem retained_eq_of_pair_sandwiches {T S : HermitianTC (Blocks L Q)}
    (h : ∀ (a b : L) (c : ℂ),
      sandwichMap (coord a + c • coord b) T = sandwichMap (coord a + c • coord b) S) :
    T = S := by
  apply operator_injective
  have ht : toTC T = toTC S := by
    apply block_ext
    intro a b
    apply (smul_right_injective (TC Q) (show (4 : ℂ) ≠ 0 by norm_num))
    change (4 : ℂ) • crossMap (coord a) (coord b) (toTC T) =
      (4 : ℂ) • crossMap (coord a) (coord b) (toTC S)
    rw [crossMap_polarization, crossMap_polarization]
    have he (c : ℂ) :
        crossMap (coord a + c • coord b) (coord a + c • coord b) (toTC T) =
        crossMap (coord a + c • coord b) (coord a + c • coord b) (toTC S) :=
      congrArg toTC (h a b c)
    rw [he 1, he (-1), he Complex.I, he (-Complex.I)]
  exact congrArg (fun R : TC (Blocks L Q) => R.val) ht

/-- Full-state integral interchange with every finite retained register.
The proof tests all complex off-diagonal blocks by operator-valued polarization. -/
theorem compressionRetained_densityIntegral [SeparableSpace H] [SeparableSpace Q]
    (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1)
    {f : X → HermitianTC (Blocks L H)} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    compressionRetainedCLM i ζ hζ htζ (densityIntegral f μ) =
      densityIntegral (fun x => compressionRetainedCLM i ζ hζ htζ (f x)) μ := by
  have hiC : Integrable (fun x => compressionRetainedCLM i ζ hζ htζ (f x)) μ :=
    (compressionRetainedCLM i ζ hζ htζ).integrable_comp hf
  have hpC : ∀ᵐ x ∂μ, Positive (compressionRetainedCLM i ζ hζ htζ (f x)) :=
    hp.mono fun _ h => compressionRetainedHermitian_positive i ζ hζ h
  apply retained_eq_of_pair_sandwiches
  intro a b c
  let A : Blocks L H →L[ℂ] H := coord a + c • coord b
  let B : Blocks L Q →L[ℂ] Q := coord a + c • coord b
  have hiA : Integrable (fun x => sandwichMap A (f x)) μ :=
    (sandwichCLM A).integrable_comp hf
  have hpA : ∀ᵐ x ∂μ, Positive (sandwichMap A (f x)) :=
    hp.mono fun _ h => sandwichMap_positive A h
  change sandwichMap B (compressionRetainedCLM i ζ hζ htζ (densityIntegral f μ)) = _
  calc
    _ = compressionCLM i ζ hζ htζ (sandwichMap A (densityIntegral f μ)) :=
      compressionRetainedHermitian_pair i ζ hζ (densityIntegral f μ) a b c
    _ = compressionCLM i ζ hζ htζ
        (densityIntegral (fun x => sandwichMap A (f x)) μ) := by
      rw [sandwich_densityIntegral A hf hp]
    _ = densityIntegral (fun x => compressionCLM i ζ hζ htζ (sandwichMap A (f x))) μ :=
      compression_densityIntegral i ζ hζ htζ hiA hpA
    _ = densityIntegral (fun x => sandwichMap B (compressionRetainedCLM i ζ hζ htζ (f x))) μ := by
      apply densityIntegral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        (compressionRetainedHermitian_pair i ζ hζ (f x) a b c).symm
    _ = _ := (sandwich_densityIntegral B hiC hpC).symm

end Retained

section Photon
open CVQKD.Fock CVQKD.Purification
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

/-- Integral interchange for the fixed canonical photon-copy channel itself. -/
theorem photonCompression_densityIntegral
    {f : X → HermitianTC (Space M)} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    photonCompressionCLM M K (densityIntegral f μ) =
      densityIntegral (fun x => photonCompressionCLM M K (f x)) μ :=
  compression_densityIntegral (cutoffInclude M K) (cutoffVacuumState M K)
    (cutoffVacuumState_positive M K) (cutoffVacuumState_trace M K) hf hp

end Photon

end CVQKD.VirtualSymmetry
