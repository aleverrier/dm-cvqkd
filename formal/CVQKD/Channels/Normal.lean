import CVQKD.TraceClass.Tensor
import CVQKD.TraceClass.TraceNormMap
import CVQKD.TraceClass.TraceNormApproximation

/-! Schrödinger channels on the actual complex trace class. Complete positivity
means positivity of the explicitly assembled entrywise action at every finite
ancillary size. No isometry, dilation, infinite amplification or source identity
is a field. Trace-norm continuity on Hermitian inputs is derived from positivity
and trace preservation. This is the Schrödinger convention: the corresponding
Heisenberg adjoint is normal; normality is not continuity in operator norm on
Schrödinger trace-class inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.Channels
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The actual finite ancillary action, defined from the map's entries. -/
def finiteAmplification (Φ : TC H →ₗ[ℂ] TC G) (I : Type*) [Fintype I] :
    TC (Blocks I H) →ₗ[ℂ] TC (Blocks I G) where
  toFun T := assemble (fun i j => Φ (block T i j))
  map_add' T S := by
    apply block_ext
    intro i j
    simp only [block_assemble, block_add, map_add]
  map_smul' c T := by
    apply block_ext
    intro i j
    simp only [block_assemble, block_smul, map_smul, RingHom.id_apply]

@[simp] theorem finiteAmplification_block (Φ : TC H →ₗ[ℂ] TC G)
    (I : Type*) [Fintype I] (T : TC (Blocks I H)) (i j : I) :
    block (finiteAmplification Φ I T) i j = Φ (block T i j) :=
  block_assemble _ i j

/-- Independent standard channel assumptions, with unrestricted infinite
trace-class input and output. The finite amplification is a defined operation. -/
structure SchrodingerCPTP (H G : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] where
  map : TC H →ₗ[ℂ] TC G
  completely_positive : ∀ (I : Type) [Fintype I] (T : TC (Blocks I H)),
    T.val.IsPositive → (finiteAmplification map I T).val.IsPositive
  trace_preserving : ∀ T : TC H, trace (map T) = trace T

namespace SchrodingerCPTP
variable (N : SchrodingerCPTP H G)

/-- Positivity follows from complete positivity at the singleton ancilla. -/
theorem positive (T : TC H) (hT : T.val.IsPositive) : (N.map T).val.IsPositive := by
  let X := tensorTC (1 : Matrix Unit Unit ℂ) T
  have hp := N.completely_positive Unit X (tensorTC_one_positive T hT)
  have hb := CVQKD.TraceClass.sandwich_positive (coord (F := G) ()) hp
  change (block (finiteAmplification N.map Unit X) () ()).val.IsPositive at hb
  simpa only [finiteAmplification_block, X, block_tensorTC, Matrix.one_apply_eq, one_smul] using hb

def hermitianMap : HermitianTC H →ₗ[ℝ] HermitianTC G := liftPositive N.map N.positive

@[simp] theorem hermitianMap_toTC (T : HermitianTC H) :
    toTC (N.hermitianMap T) = N.map (toTC T) := rfl

theorem hermitianMap_positive {T : HermitianTC H} (hT : Positive T) :
    Positive (N.hermitianMap T) := N.positive (toTC T) hT

@[simp] theorem hermitianMap_trace (T : HermitianTC H) :
    realTrace (N.hermitianMap T) = realTrace T :=
  congrArg Complex.re (N.trace_preserving (toTC T))

/-- The channel is bounded in the genuine Hermitian trace norm. -/
theorem hermitianMap_norm_le (T : HermitianTC H) : ‖N.hermitianMap T‖ ≤ ‖T‖ := by
  simpa only [one_mul] using positiveMap_norm_le N.hermitianMap
    (fun _ h => N.hermitianMap_positive h) (show (0 : ℝ) ≤ 1 by norm_num)
    (fun T _ => by rw [N.hermitianMap_trace, one_mul]) T

/-- Continuous Schrödinger action, with its trace-norm bound proved above. -/
def hermitian : HermitianTC H →L[ℝ] HermitianTC G :=
  N.hermitianMap.mkContinuous 1 (fun T => by simpa only [one_mul] using N.hermitianMap_norm_le T)

@[simp] theorem hermitian_apply (T : HermitianTC H) : N.hermitian T = N.hermitianMap T := rfl

@[simp] theorem hermitian_toTC (T : HermitianTC H) : toTC (N.hermitian T) = N.map (toTC T) := rfl

theorem hermitian_positive {T : HermitianTC H} (hT : Positive T) :
    Positive (N.hermitian T) := N.hermitianMap_positive hT

@[simp] theorem hermitian_trace (T : HermitianTC H) : realTrace (N.hermitian T) = realTrace T :=
  N.hermitianMap_trace T

theorem hermitian_norm_le (T : HermitianTC H) : ‖N.hermitian T‖ ≤ ‖T‖ := N.hermitianMap_norm_le T

/-- Finite ancillary amplification also preserves the actual total trace. -/
theorem finiteAmplification_trace (I : Type*) [Fintype I] (T : TC (Blocks I H)) :
    trace (finiteAmplification N.map I T) = trace T := by
  rw [trace_eq_sum_block, trace_eq_sum_block]
  simp only [finiteAmplification_block, N.trace_preserving]

/-- An auxiliary ambient-operator bound, used only to construct the infinite
source action. The security distance remains the Hermitian trace norm. -/
theorem rankOne_operator_norm_le (x : H) : ‖(N.map (rankOneTC x x)).val‖ ≤ ‖x‖ ^ 2 := by
  have h := (N.hermitian_positive (rankOneHermitian_positive x)).operator_norm_le
  rw [N.hermitian_trace, rankOneHermitian_trace] at h
  exact h

end SchrodingerCPTP
end CVQKD.Channels
