import CVQKD.TraceClass.Isometry
import CVQKD.TraceClass.OutputAction
import CVQKD.TraceClass.Tensor
import CVQKD.TraceClass.TraceNormMap
import CVQKD.Purification.CutoffAction

/-! Fixed isometric-copy compression. The discarded complement is sent to a
fixed state, on all trace-class inputs and with every finite retained register. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Operator ContinuousLinearMap

variable {Q H : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The fixed copied subspace projection. -/
def copyProjection (i : Q →ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  i.toContinuousLinearMap ∘L i.toContinuousLinearMap.adjoint

/-- Its orthogonal complement; this never depends on an attack's Schmidt support. -/
def copyResidual (i : Q →ₗᵢ[ℂ] H) : H →L[ℂ] H := 1 - copyProjection i

@[simp] theorem copyProjection_adjoint (i : Q →ₗᵢ[ℂ] H) :
    (copyProjection i).adjoint = copyProjection i := by
  simp [copyProjection, adjoint_comp]

@[simp] theorem copyProjection_idempotent (i : Q →ₗᵢ[ℂ] H) :
    copyProjection i ∘L copyProjection i = copyProjection i := by
  change i.toContinuousLinearMap ∘L
    (i.toContinuousLinearMap.adjoint ∘L i.toContinuousLinearMap) ∘L
      i.toContinuousLinearMap.adjoint = _
  rw [i.adjoint_comp_self]
  ext x
  rfl

@[simp] theorem copyResidual_adjoint (i : Q →ₗᵢ[ℂ] H) :
    (copyResidual i).adjoint = copyResidual i := by simp [copyResidual]

@[simp] theorem copyResidual_comp_inclusion (i : Q →ₗᵢ[ℂ] H) :
    copyResidual i ∘L i.toContinuousLinearMap = 0 := by
  simp only [copyResidual, sub_comp, copyProjection, comp_assoc, i.adjoint_comp_self]
  ext x
  simp

@[simp] theorem copyResidual_comp_projection (i : Q →ₗᵢ[ℂ] H) :
    copyResidual i ∘L copyProjection i = 0 := by
  simp only [copyResidual, sub_comp, copyProjection_idempotent]
  ext x
  simp

@[simp] theorem copyResidual_idempotent (i : Q →ₗᵢ[ℂ] H) :
    copyResidual i ∘L copyResidual i = copyResidual i := by
  conv_lhs => rhs; rw [copyResidual]
  rw [comp_sub, copyResidual_comp_projection, sub_zero]
  ext x
  rfl

@[simp] theorem inclusion_adjoint_comp_residual (i : Q →ₗᵢ[ℂ] H) :
    i.toContinuousLinearMap.adjoint ∘L copyResidual i = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (copyResidual_comp_inclusion i)
  simpa only [adjoint_comp, copyResidual_adjoint, map_zero] using h

private theorem split_completeness (i : Q →ₗᵢ[ℂ] H) :
    (copyProjection i).adjoint ∘L copyProjection i +
      (copyResidual i).adjoint ∘L copyResidual i = 1 := by
  rw [copyProjection_adjoint, copyResidual_adjoint, copyProjection_idempotent]
  simp only [copyResidual, comp_sub, sub_comp, copyProjection_idempotent]
  ext x
  simp only [add_apply, sub_apply, comp_apply, one_apply_eq_self]
  abel

private def copySplitMap (i : Q →ₗᵢ[ℂ] H) : H →L[ℂ] Blocks (Fin 2) H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![copyProjection i, copyResidual i]

private theorem copySplitMap_inner (i : Q →ₗᵢ[ℂ] H) (x y : H) :
    inner ℂ (copySplitMap i x) (copySplitMap i y) = inner ℂ x y := by
  change (∑ j : Fin 2, inner ℂ ((![copyProjection i, copyResidual i] j) x)
    ((![copyProjection i, copyResidual i] j) y)) = _
  rw [Fin.sum_univ_two]
  change inner ℂ (copyProjection i x) (copyProjection i y) +
    inner ℂ (copyResidual i x) (copyResidual i y) = _
  rw [← adjoint_inner_right, ← adjoint_inner_right, ← inner_add_right]
  change inner ℂ x (((copyProjection i).adjoint ∘L copyProjection i +
    (copyResidual i).adjoint ∘L copyResidual i) y) = _
  rw [split_completeness]
  rfl

private def copySplitIsometry (i : Q →ₗᵢ[ℂ] H) : H →ₗᵢ[ℂ] Blocks (Fin 2) H :=
  (copySplitMap i).toLinearMap.isometryOfInner (copySplitMap_inner i)

private theorem copySplit_block (i : Q →ₗᵢ[ℂ] H) (T : TC H) (j : Fin 2) :
    block (crossMap (copySplitIsometry i).toContinuousLinearMap
      (copySplitIsometry i).toContinuousLinearMap T) j j =
      crossMap (![copyProjection i, copyResidual i] j)
        (![copyProjection i, copyResidual i] j) T := by
  change crossMap (coord (F := H) j) (coord (F := H) j) (crossMap _ _ T) = _
  rw [crossMap_comp]
  rfl

/-- Exact complementary trace splitting, for arbitrary complex trace-class T. -/
theorem copy_trace_split (i : Q →ₗᵢ[ℂ] H) (T : TC H) :
    trace (crossMap i.toContinuousLinearMap.adjoint i.toContinuousLinearMap.adjoint T) +
      trace (crossMap (copyResidual i) (copyResidual i) T) = trace T := by
  have h := trace_isometry (copySplitIsometry i) T
  rw [trace_eq_sum_block, Fin.sum_univ_two, copySplit_block, copySplit_block] at h
  have hfirst := trace_isometry i
    (crossMap i.toContinuousLinearMap.adjoint i.toContinuousLinearMap.adjoint T)
  rw [crossMap_comp] at hfirst
  change trace (crossMap (copyProjection i) (copyProjection i) T) = _ at hfirst
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hfirst] using h

/-- Full complex-linear channel: the entire orthogonal complement is replaced
by ζ, without dividing by a state trace or a passing probability. -/
def compression (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) : TC H →ₗ[ℂ] TC Q :=
  crossMap i.toContinuousLinearMap.adjoint i.toContinuousLinearMap.adjoint +
    (trace.comp (crossMap (copyResidual i) (copyResidual i))).smulRight ζ

@[simp] theorem compression_apply (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (T : TC H) :
    compression i ζ T =
      crossMap i.toContinuousLinearMap.adjoint i.toContinuousLinearMap.adjoint T +
        trace (crossMap (copyResidual i) (copyResidual i) T) • ζ := rfl

theorem compression_trace (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : trace ζ = 1) (T : TC H) :
    trace (compression i ζ T) = trace T := by
  rw [compression_apply, map_add, map_smul, hζ]
  simpa only [smul_eq_mul, mul_one] using copy_trace_split i T

theorem compression_positive (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive)
    (T : TC H) (hT : T.val.IsPositive) : (compression i ζ T).val.IsPositive := by
  have hr : (crossMap (copyResidual i) (copyResidual i) T).val.IsPositive :=
    hT.conj_adjoint (copyResidual i)
  rw [compression_apply, Submodule.coe_add, Submodule.coe_smul, trace_positive _ hr]
  apply (hT.conj_adjoint i.toContinuousLinearMap.adjoint).add
  apply hζ.smul_of_nonneg
  exact_mod_cast ENNReal.toReal_nonneg

private theorem crossMap_zero_left {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (B : H →L[ℂ] G) (T : TC H) :
    crossMap 0 B T = 0 := by
  apply Subtype.ext
  ext x
  simp [crossMap_val]

/-- The residual sandwich trace equals the trace of the manuscript's one-sided
product `(I-ii†)T`; both are defined on the full complex trace class. -/
theorem copyResidual_trace_product (i : Q →ₗᵢ[ℂ] H) (T : TC H) :
    trace (crossMap (copyResidual i) (copyResidual i) T) =
      trace (crossMap (copyResidual i) 1 T) := by
  have h := copy_trace_split i (crossMap (copyResidual i) 1 T)
  simp only [crossMap_comp, inclusion_adjoint_comp_residual, crossMap_zero_left,
    map_zero, zero_add, copyResidual_idempotent] at h
  have hcomp : copyResidual i ∘L (1 : H →L[ℂ] H) = copyResidual i := by ext x; rfl
  rwa [hcomp] at h

/-- Compression is the identity on every operator included from the fixed copy. -/
theorem compression_include (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (T : TC Q) :
    compression i ζ (crossMap i.toContinuousLinearMap i.toContinuousLinearMap T) = T := by
  rw [compression_apply, crossMap_comp, crossMap_comp, i.adjoint_comp_self,
    crossMap_one, copyResidual_comp_inclusion, crossMap_zero_left, map_zero,
    zero_smul, add_zero]

theorem compression_supported (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (T : TC H)
    (hT : sandwich (copyProjection i) T.val = T.val) :
    crossMap i.toContinuousLinearMap i.toContinuousLinearMap (compression i ζ T) = T := by
  let S := crossMap i.toContinuousLinearMap.adjoint i.toContinuousLinearMap.adjoint T
  have hS : crossMap i.toContinuousLinearMap i.toContinuousLinearMap S = T := by
    dsimp only [S]
    rw [crossMap_comp]
    exact Subtype.ext hT
  calc
    _ = crossMap i.toContinuousLinearMap i.toContinuousLinearMap
      (compression i ζ (crossMap i.toContinuousLinearMap i.toContinuousLinearMap S)) :=
        congrArg (fun R => crossMap i.toContinuousLinearMap i.toContinuousLinearMap
          (compression i ζ R)) hS.symm
    _ = T := by rw [compression_include, hS]

section Retained
variable {L : Type*} [Fintype L]

/-- The actual channel on every block of an arbitrary finite retained register. -/
def compressionRetained (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) :
    TC (Blocks L H) →ₗ[ℂ] TC (Blocks L Q) where
  toFun T := assemble (fun a b => compression i ζ (block T a b))
  map_add' T S := by
    apply block_ext
    intro a b
    simp only [block_assemble, block_add, map_add]
  map_smul' c T := by
    apply block_ext
    intro a b
    simp only [block_assemble, block_smul, map_smul]
    rfl

@[simp] theorem block_compressionRetained (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (T : TC (Blocks L H)) (a b : L) :
    block (compressionRetained i ζ T) a b = compression i ζ (block T a b) :=
  block_assemble _ _ _

/-- The retained-register channel is a sum of an actual local sandwich and a
positive replacement after tracing only the discarded quantum system. -/
theorem compressionRetained_eq (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (T : TC (Blocks L H)) :
    compressionRetained i ζ T =
      crossMap (onOutput i.toContinuousLinearMap.adjoint)
        (onOutput i.toContinuousLinearMap.adjoint) T +
      tensorTC (marginal (crossMap (onOutput (copyResidual i))
        (onOutput (copyResidual i)) T)) ζ := by
  apply block_ext
  intro a b
  rw [block_compressionRetained, block_add, block_outputCross, block_tensorTC,
    marginal_apply, block_outputCross, compression_apply]

/-- Complete positivity at every finite ancillary size, including arbitrary
infinite-dimensional middle inputs. -/
theorem compressionRetained_positive [DecidableEq L] (i : Q →ₗᵢ[ℂ] H)
    (ζ : TC Q) (hζ : ζ.val.IsPositive) (T : TC (Blocks L H)) (hT : T.val.IsPositive) :
    (compressionRetained i ζ T).val.IsPositive := by
  rw [compressionRetained_eq, Submodule.coe_add]
  apply (hT.conj_adjoint (onOutput i.toContinuousLinearMap.adjoint)).add
  apply tensorTC_positive _ _ ζ hζ
  apply marginal_positive
  exact hT.conj_adjoint (onOutput (copyResidual i))

theorem compressionRetained_trace (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : trace ζ = 1)
    (T : TC (Blocks L H)) : trace (compressionRetained i ζ T) = trace T := by
  rw [trace_eq_sum_block, trace_eq_sum_block T]
  apply Finset.sum_congr rfl
  intro j _
  rw [block_compressionRetained, compression_trace i ζ hζ]

theorem compressionRetained_include (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (T : TC (Blocks L Q)) :
    compressionRetained i ζ
      (crossMap (onOutput i.toContinuousLinearMap) (onOutput i.toContinuousLinearMap) T) = T := by
  apply block_ext
  intro a b
  rw [block_compressionRetained, block_outputCross, compression_include]

end Retained

section Hermitian
open CVQKD.TraceClass.HermitianTC

/-- The actual real-linear restriction to self-adjoint trace-class operators. -/
def compressionHermitian (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive) :
    HermitianTC H →ₗ[ℝ] HermitianTC Q :=
  liftPositive (compression i ζ) (compression_positive i ζ hζ)

@[simp] theorem compressionHermitian_toTC (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (T : HermitianTC H) :
    toTC (compressionHermitian i ζ hζ T) = compression i ζ (toTC T) := rfl

theorem compressionHermitian_positive (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) {T : HermitianTC H} (hT : Positive T) :
    Positive (compressionHermitian i ζ hζ T) :=
  compression_positive i ζ hζ (toTC T) hT

theorem compressionHermitian_trace (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1) (T : HermitianTC H) :
    realTrace (compressionHermitian i ζ hζ T) = realTrace T :=
  congrArg Complex.re (compression_trace i ζ htζ (toTC T))

theorem compressionHermitian_norm_le (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1) (T : HermitianTC H) :
    ‖compressionHermitian i ζ hζ T‖ ≤ ‖T‖ := by
  have h := positiveMap_norm_le (compressionHermitian i ζ hζ)
    (fun _ h => compressionHermitian_positive i ζ hζ h) (k := 1) zero_le_one
    (fun A _ => by rw [compressionHermitian_trace i ζ hζ htζ A, one_mul]) T
  simpa only [one_mul] using h

/-- Trace-norm continuity is proved from positive trace preservation. -/
def compressionCLM (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive)
    (htζ : trace ζ = 1) : HermitianTC H →L[ℝ] HermitianTC Q :=
  (compressionHermitian i ζ hζ).mkContinuous 1 (fun T => by
    simpa only [one_mul] using compressionHermitian_norm_le i ζ hζ htζ T)

theorem compressionCLM_norm_sub_le (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1) (T S : HermitianTC H) :
    ‖compressionCLM i ζ hζ htζ T - compressionCLM i ζ hζ htζ S‖ ≤ ‖T - S‖ := by
  rw [← map_sub]
  exact compressionHermitian_norm_le i ζ hζ htζ (T - S)

variable {L : Type*} [Fintype L] [DecidableEq L]

def compressionRetainedHermitian (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive) :
    HermitianTC (Blocks L H) →ₗ[ℝ] HermitianTC (Blocks L Q) :=
  liftPositive (compressionRetained i ζ) (compressionRetained_positive i ζ hζ)

@[simp] theorem compressionRetainedHermitian_toTC (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (T : HermitianTC (Blocks L H)) :
    toTC (compressionRetainedHermitian i ζ hζ T) = compressionRetained i ζ (toTC T) := rfl

theorem compressionRetainedHermitian_positive (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) {T : HermitianTC (Blocks L H)} (hT : Positive T) :
    Positive (compressionRetainedHermitian i ζ hζ T) :=
  compressionRetained_positive i ζ hζ (toTC T) hT

theorem compressionRetainedHermitian_trace (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1) (T : HermitianTC (Blocks L H)) :
    realTrace (compressionRetainedHermitian i ζ hζ T) = realTrace T :=
  congrArg Complex.re (compressionRetained_trace i ζ htζ (toTC T))

theorem compressionRetainedHermitian_norm_le (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1) (T : HermitianTC (Blocks L H)) :
    ‖compressionRetainedHermitian i ζ hζ T‖ ≤ ‖T‖ := by
  have h := positiveMap_norm_le (compressionRetainedHermitian i ζ hζ)
    (fun _ h => compressionRetainedHermitian_positive i ζ hζ h) (k := 1) zero_le_one
    (fun A _ => by rw [compressionRetainedHermitian_trace i ζ hζ htζ A, one_mul]) T
  simpa only [one_mul] using h

def compressionRetainedCLM (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive)
    (htζ : trace ζ = 1) : HermitianTC (Blocks L H) →L[ℝ] HermitianTC (Blocks L Q) :=
  (compressionRetainedHermitian i ζ hζ).mkContinuous 1 (fun T => by
    simpa only [one_mul] using compressionRetainedHermitian_norm_le i ζ hζ htζ T)

theorem compressionRetainedCLM_norm_sub_le (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q)
    (hζ : ζ.val.IsPositive) (htζ : trace ζ = 1) (T S : HermitianTC (Blocks L H)) :
    ‖compressionRetainedCLM i ζ hζ htζ T - compressionRetainedCLM i ζ hζ htζ S‖ ≤ ‖T - S‖ := by
  rw [← map_sub]
  exact compressionRetainedHermitian_norm_le i ζ hζ htζ (T - S)

end Hermitian

section Photon
open CVQKD.Fock CVQKD.Purification
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

/-- The vacuum coordinate in the fixed canonical photon space Q_K. -/
def cutoffVacuum : EuclideanSpace ℂ (CutoffIndex M K) :=
  EuclideanSpace.basisFun (CutoffIndex M K) ℂ ⟨0, by simp⟩

omit [DecidableEq M] in
theorem cutoffVacuum_norm : ‖cutoffVacuum M K‖ = 1 :=
  (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).orthonormal.norm_eq_one _

theorem cutoffVacuum_include : cutoffInclude M K (cutoffVacuum M K) = occupationKet 0 :=
  cutoffInclude_basis M K _

/-- The one fixed replacement state, independent of the attack and component. -/
def cutoffVacuumState : TC (EuclideanSpace ℂ (CutoffIndex M K)) :=
  rankOneTC (cutoffVacuum M K) (cutoffVacuum M K)

omit [DecidableEq M] in
theorem cutoffVacuumState_positive : (cutoffVacuumState M K).val.IsPositive :=
  InnerProductSpace.isPositive_rankOne_self _

omit [DecidableEq M] in
theorem cutoffVacuumState_trace : trace (cutoffVacuumState M K) = 1 := by
  rw [cutoffVacuumState, trace_rankOneTC, inner_self_eq_norm_sq_to_K, cutoffVacuum_norm]
  norm_num

theorem cutoffInclude_adjoint_coordinates (x : Space M) :
    (cutoffInclude M K).toContinuousLinearMap.adjoint x = cutoffCoordinates M K x := by
  ext a
  rw [← EuclideanSpace.basisFun_inner, adjoint_inner_right]
  change inner ℂ (cutoffInclude M K (EuclideanSpace.basisFun (CutoffIndex M K) ℂ a)) x = _
  rw [cutoffInclude_basis, occupationKet_inner_vector]
  rfl

/-- The projection in the channel is the established fixed occupation cutoff. -/
theorem copyProjection_cutoffInclude : copyProjection (cutoffInclude M K) = photonCutoff M K := by
  apply ContinuousLinearMap.ext
  intro x
  change cutoffInclude M K ((cutoffInclude M K).toContinuousLinearMap.adjoint x) = _
  rw [cutoffInclude_adjoint_coordinates, cutoffInclude_coordinates]

/-- Actual fixed photon compression on all full Fock-space trace-class inputs. -/
def photonCompression : TC (Space M) →ₗ[ℂ] TC (EuclideanSpace ℂ (CutoffIndex M K)) :=
  compression (cutoffInclude M K) (cutoffVacuumState M K)

theorem photonCompression_positive (T : TC (Space M)) (hT : T.val.IsPositive) :
    (photonCompression M K T).val.IsPositive :=
  compression_positive _ _ (cutoffVacuumState_positive M K) T hT

theorem photonCompression_trace (T : TC (Space M)) :
    trace (photonCompression M K T) = trace T :=
  compression_trace _ _ (cutoffVacuumState_trace M K) T

theorem photonCompression_include (T : TC (EuclideanSpace ℂ (CutoffIndex M K))) :
    photonCompression M K
      (crossMap (cutoffInclude M K).toContinuousLinearMap
        (cutoffInclude M K).toContinuousLinearMap T) = T :=
  compression_include _ _ T

theorem photonCompression_supported (T : TC (Space M))
    (hT : sandwich (photonCutoff M K) T.val = T.val) :
    crossMap (cutoffInclude M K).toContinuousLinearMap
      (cutoffInclude M K).toContinuousLinearMap (photonCompression M K T) = T := by
  apply compression_supported
  rwa [copyProjection_cutoffInclude]

/-- The actual fixed photon channel with its proved trace-norm continuity. -/
def photonCompressionCLM :
    HermitianTC (Space M) →L[ℝ] HermitianTC (EuclideanSpace ℂ (CutoffIndex M K)) :=
  compressionCLM (cutoffInclude M K) (cutoffVacuumState M K)
    (cutoffVacuumState_positive M K) (cutoffVacuumState_trace M K)

@[simp] theorem photonCompressionCLM_toTC (T : HermitianTC (Space M)) :
    HermitianTC.toTC (photonCompressionCLM M K T) = photonCompression M K (HermitianTC.toTC T) := rfl

theorem photonCompressionCLM_norm_sub_le (T S : HermitianTC (Space M)) :
    ‖photonCompressionCLM M K T - photonCompressionCLM M K S‖ ≤ ‖T - S‖ :=
  compressionCLM_norm_sub_le _ _ _ _ T S

end Photon
end CVQKD.VirtualSymmetry
