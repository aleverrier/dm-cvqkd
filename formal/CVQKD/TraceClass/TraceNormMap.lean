import CVQKD.TraceClass.TraceNorm
import CVQKD.TraceClass.Isometry

/-! Positive maps bounded on the positive trace are bounded for the actual
Hermitian trace norm. In particular positive trace-preserving maps contract
Hermitian differences. No continuity in the old operator norm is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal ComplexOrder
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def ofSelfAdjoint (T : TC H) (hT : T.val.adjoint = T.val) : HermitianTC H :=
  ⟨T.val, mem_iff_selfAdjoint.mpr ⟨T.property, hT⟩⟩

@[simp] theorem operator_ofSelfAdjoint (T : TC H) (hT : T.val.adjoint = T.val) :
    operator (ofSelfAdjoint T hT) = T.val := rfl

@[simp] theorem toTC_ofSelfAdjoint (T : TC H) (hT : T.val.adjoint = T.val) :
    toTC (ofSelfAdjoint T hT) = T := rfl

theorem positiveMap_adjoint (Φ : TC H →ₗ[ℂ] TC G)
    (hΦ : ∀ T : TC H, T.val.IsPositive → (Φ T).val.IsPositive) (T : HermitianTC H) :
    (Φ (toTC T)).val.adjoint = (Φ (toTC T)).val := by
  obtain ⟨A, B, hA, hB, rfl⟩ := positive_decomposition T
  simp only [map_sub, Submodule.coe_sub, map_sub]
  rw [(hΦ (toTC A) hA).isSymmetric.clm_adjoint_eq,
    (hΦ (toTC B) hB).isSymmetric.clm_adjoint_eq]

def liftPositive (Φ : TC H →ₗ[ℂ] TC G)
    (hΦ : ∀ T : TC H, T.val.IsPositive → (Φ T).val.IsPositive) :
    HermitianTC H →ₗ[ℝ] HermitianTC G where
  toFun T := ofSelfAdjoint (Φ (toTC T)) (positiveMap_adjoint Φ hΦ T)
  map_add' T S := by apply operator_injective; simp [map_add]
  map_smul' c T := by
    apply operator_injective
    change (Φ (toTC (c • T))).val = operator (c • ofSelfAdjoint _ _)
    rw [toTC.map_smul]
    change ((Φ.restrictScalars ℝ) (c • toTC T)).val = _
    rw [(Φ.restrictScalars ℝ).map_smul]
    rfl

@[simp] theorem liftPositive_toTC (Φ : TC H →ₗ[ℂ] TC G)
    (hΦ : ∀ T : TC H, T.val.IsPositive → (Φ T).val.IsPositive) (T : HermitianTC H) :
    toTC (liftPositive Φ hΦ T) = Φ (toTC T) := rfl

@[simp] theorem liftPositive_operator (Φ : TC H →ₗ[ℂ] TC G)
    (hΦ : ∀ T : TC H, T.val.IsPositive → (Φ T).val.IsPositive) (T : HermitianTC H) :
    operator (liftPositive Φ hΦ T) = (Φ (toTC T)).val := rfl

theorem liftPositive_positive (Φ : TC H →ₗ[ℂ] TC G)
    (hΦ : ∀ T : TC H, T.val.IsPositive → (Φ T).val.IsPositive)
    {T : HermitianTC H} (hT : Positive T) : Positive (liftPositive Φ hΦ T) :=
  hΦ (toTC T) hT

theorem positiveMap_norm_le (Φ : HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ T, Positive T → Positive (Φ T)) {k : ℝ} (hk : 0 ≤ k)
    (ht : ∀ T, Positive T → realTrace (Φ T) ≤ k * realTrace T) (T : HermitianTC H) :
    ‖Φ T‖ ≤ k * ‖T‖ := by
  have hcost : ∀ A B : HermitianTC H, Positive A → Positive B → T = A - B →
      traceNorm (Φ T) ≤ k * (realTrace A + realTrace B) := by
    intro A B hA hB hT
    have h := traceNorm_le_decomposition (hΦ A hA) (hΦ B hB)
      (by rw [hT, map_sub] : Φ T = Φ A - Φ B)
    exact h.trans (by simpa only [mul_add] using add_le_add (ht A hA) (ht B hB))
  change traceNorm (Φ T) ≤ k * traceNorm T
  rcases eq_or_lt_of_le hk with rfl | hk
  · obtain ⟨A, B, hA, hB, hT⟩ := positive_decomposition T
    simpa using hcost A B hA hB hT
  · have h : traceNorm (Φ T) / k ≤ traceNorm T := by
      apply le_traceNorm
      intro A B hA hB hT
      exact (div_le_iff₀ hk).mpr (by simpa only [mul_comm] using hcost A B hA hB hT)
    exact (div_le_iff₀ hk).mp h |>.trans_eq (mul_comm _ _)

def positiveMapCLM (Φ : HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ T, Positive T → Positive (Φ T)) {k : ℝ} (hk : 0 ≤ k)
    (ht : ∀ T, Positive T → realTrace (Φ T) ≤ k * realTrace T) :
    HermitianTC H →L[ℝ] HermitianTC G :=
  Φ.mkContinuous k (positiveMap_norm_le Φ hΦ hk ht)

def operatorCLM : HermitianTC H →L[ℝ] (H →L[ℂ] H) :=
  operator.mkContinuous 1 (by
    intro T
    change ‖operator T‖ ≤ 1 * traceNorm T
    simpa only [one_mul] using operator_norm_le_traceNorm T)

def traceCLM : HermitianTC H →L[ℝ] ℝ :=
  realTrace.mkContinuous 1 (by
    intro T
    change ‖realTrace T‖ ≤ 1 * traceNorm T
    simpa only [Real.norm_eq_abs, one_mul] using abs_trace_le_traceNorm T)

def sandwichMap (A : H →L[ℂ] G) : HermitianTC H →ₗ[ℝ] HermitianTC G :=
  liftPositive (crossMap A A) (fun _ h => sandwich_positive A h)

@[simp] theorem sandwichMap_operator (A : H →L[ℂ] G) (T : HermitianTC H) :
    operator (sandwichMap A T) = sandwich A (operator T) := rfl

theorem sandwichMap_positive (A : H →L[ℂ] G) {T : HermitianTC H} (hT : Positive T) :
    Positive (sandwichMap A T) := sandwich_positive A hT

theorem sandwichMap_trace_le (A : H →L[ℂ] G) {T : HermitianTC H} (hT : Positive T) :
    realTrace (sandwichMap A T) ≤ ‖A‖ ^ 2 * realTrace T := by
  rw [positive_trace _ (sandwichMap_positive A hT), positive_trace _ hT,
    sandwichMap_operator]
  have hfin := (positive_mem_iff hT).mp (operator_mem T)
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (positiveTrace_sandwich_le A hT)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ‖A‖)] using h

theorem sandwichMap_norm_le (A : H →L[ℂ] G) (T : HermitianTC H) :
    ‖sandwichMap A T‖ ≤ ‖A‖ ^ 2 * ‖T‖ :=
  positiveMap_norm_le (sandwichMap A) (fun _ h => sandwichMap_positive A h)
    (sq_nonneg _) (fun _ h => sandwichMap_trace_le A h) T

def sandwichCLM (A : H →L[ℂ] G) : HermitianTC H →L[ℝ] HermitianTC G :=
  (sandwichMap A).mkContinuous (‖A‖ ^ 2) (sandwichMap_norm_le A)

theorem sandwichMap_contraction (A : H →L[ℂ] G) (hA : ‖A‖ ≤ 1) (T : HermitianTC H) :
    ‖sandwichMap A T‖ ≤ ‖T‖ := by
  apply (sandwichMap_norm_le A T).trans
  have h : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
  simpa using mul_le_mul_of_nonneg_right h (norm_nonneg T)

theorem sandwichMap_isometry_norm (A : H →ₗᵢ[ℂ] G) (T : HermitianTC H) :
    ‖sandwichMap A.toContinuousLinearMap T‖ = ‖T‖ := by
  apply le_antisymm (sandwichMap_contraction _ (isometry_norm_le A) T)
  have h := sandwichMap_contraction A.toContinuousLinearMap.adjoint
    (by simpa using isometry_norm_le A) (sandwichMap A.toContinuousLinearMap T)
  have hid : sandwichMap A.toContinuousLinearMap.adjoint
      (sandwichMap A.toContinuousLinearMap T) = T := by
    apply operator_injective
    simp only [sandwichMap_operator, sandwich, adjoint_adjoint]
    change (A.toContinuousLinearMap.adjoint ∘L A.toContinuousLinearMap) ∘L operator T ∘L
      (A.toContinuousLinearMap.adjoint ∘L A.toContinuousLinearMap) = operator T
    rw [A.adjoint_comp_self]
    ext x
    rfl
  rwa [hid] at h

end CVQKD.TraceClass.HermitianTC
