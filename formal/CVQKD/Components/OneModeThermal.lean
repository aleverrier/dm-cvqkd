import CVQKD.Components.OneModeDisplacement
import CVQKD.TraceClass.PositiveSeries

/-! The literal countable one-mode thermal operator in the existing occupation
space, including zero ratio and convergence in the genuine trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  InnerProductSpace

def oneOccupation : ℕ ≃ Occupation (Fin 1) where
  toFun k := Finsupp.single 0 k
  invFun d := d 0
  left_inv k := by simp
  right_inv d := by
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp

@[simp] theorem oneOccupation_apply (k : ℕ) : oneOccupation k 0 = k := by simp [oneOccupation]

def oneModeBasis : HilbertBasis ℕ ℂ (Space (Fin 1)) :=
  HilbertBasis.ofRepr (occupationReindex oneOccupation)

theorem oneModeBasis_eq_ket (k : ℕ) : oneModeBasis k = occupationKet (oneOccupation k) := by
  apply ext_inner_right ℂ
  intro v
  rw [← oneModeBasis.repr_apply_apply, occupationKet_inner_vector]
  rfl

@[simp] theorem oneModeBasis_inner (j k : ℕ) :
    inner ℂ (oneModeBasis j) (oneModeBasis k) = if j = k then 1 else 0 := by
  simp only [oneModeBasis_eq_ket, occupationKet_inner, oneOccupation.injective.eq_iff]

@[simp] theorem oneModeBasis_norm (k : ℕ) : ‖oneModeBasis k‖ = 1 :=
  oneModeBasis.orthonormal.norm_eq_one k

def thermalWeight (r : ℝ) (k : ℕ) : ℝ := (1 - r) * r ^ k

theorem thermalWeight_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    0 ≤ thermalWeight r k := mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0 _)

theorem thermalWeight_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (thermalWeight r) 1 := by
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 - r)
  simpa only [thermalWeight, mul_inv_cancel₀ (sub_pos.mpr hr1).ne'] using! h

def thermalTerm (r : ℝ) (k : ℕ) : HermitianTC (Space (Fin 1)) :=
  thermalWeight r k • rankOneHermitian (oneModeBasis k)

theorem thermalTerm_positive {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Positive (thermalTerm r k) :=
  (rankOneHermitian_positive _).smul (thermalWeight_nonneg hr0 hr1 k)

theorem thermalTerm_trace (r : ℝ) (k : ℕ) : realTrace (thermalTerm r k) = thermalWeight r k := by
  simp only [thermalTerm, map_smul, rankOneHermitian_trace, oneModeBasis_norm, one_pow,
    smul_eq_mul, mul_one]

theorem thermalTerm_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ‖thermalTerm r k‖ = thermalWeight r k := by
  change traceNorm (thermalTerm r k) = _
  rw [(thermalTerm_positive hr0 hr1 k).traceNorm_eq, thermalTerm_trace]

theorem thermalTerm_integrable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Integrable (thermalTerm r) Measure.count := by
  apply integrable_count_iff.mpr
  simpa only [thermalTerm_norm hr0 hr1] using (thermalWeight_hasSum hr0 hr1).summable

def thermalOperator (r : ℝ) : HermitianTC (Space (Fin 1)) :=
  densityIntegral (thermalTerm r) Measure.count

theorem thermalOperator_positive {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Positive (thermalOperator r) := densityIntegral_positive (thermalTerm_integrable hr0 hr1)
      (Filter.Eventually.of_forall (thermalTerm_positive hr0 hr1))

theorem thermalOperator_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (thermalTerm r) (thermalOperator r) :=
  densityIntegral_count_hasSum (thermalTerm_integrable hr0 hr1) (thermalTerm_positive hr0 hr1)

theorem thermalOperator_trace {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    realTrace (thermalOperator r) = 1 := by
  have h := traceCLM.hasSum (thermalOperator_hasSum hr0 hr1)
  change HasSum (fun k => realTrace (thermalTerm r k)) (realTrace (thermalOperator r)) at h
  simp only [thermalTerm_trace] at h
  exact h.unique (thermalWeight_hasSum hr0 hr1)

theorem thermalOperator_eigen {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    operator (thermalOperator r) (oneModeBasis k) = (thermalWeight r k : ℂ) • oneModeBasis k := by
  have h := (ContinuousLinearMap.apply ℂ (Space (Fin 1)) (oneModeBasis k)).hasSum
    ((operatorCLM (H := Space (Fin 1))).hasSum (thermalOperator_hasSum hr0 hr1))
  change HasSum (fun j => operator (thermalTerm r j) (oneModeBasis k))
    (operator (thermalOperator r) (oneModeBasis k)) at h
  have he (j : ℕ) : operator (thermalTerm r j) (oneModeBasis k) =
      if j = k then (thermalWeight r k : ℂ) • oneModeBasis k else 0 := by
    rw [thermalTerm, map_smul, rankOneHermitian_operator, smul_apply,
      rankOne_apply, oneModeBasis_inner]
    by_cases hj : j = k
    · subst j; simp
    · simp [hj]
  simp only [he] at h
  exact h.unique (hasSum_ite_eq k _)

theorem oneModeCoeff_conj_mul (z w : ℂ) (k : ℕ) :
    conj (opticalCoeff (oneModeAmplitude z) (oneOccupation k)) *
      opticalCoeff (oneModeAmplitude w) (oneOccupation k) =
      Complex.exp (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2) *
        (conj z * w) ^ k / (k.factorial : ℂ) := by
  simp only [opticalCoeff, map_mul, Complex.conj_ofReal]
  calc
    _ = ((Real.exp (-‖oneModeAmplitude z‖ ^ 2 / 2) : ℂ) *
        (Real.exp (-‖oneModeAmplitude w‖ ^ 2 / 2) : ℂ)) *
          (conj (exponentialCoeff (oneModeAmplitude z) (oneOccupation k)) *
            exponentialCoeff (oneModeAmplitude w) (oneOccupation k)) := by ring
    _ = _ := by
      rw [exponentialCoeff_conj_mul]
      simp only [Fin.prod_univ_one, oneModeAmplitude_apply, oneOccupation_apply,
        oneCopyAlice_norm_sq, Complex.ofReal_exp, ← Complex.exp_add]
      have he : (((-‖z‖ ^ 2 / 2 : ℝ) : ℂ) + ((-‖w‖ ^ 2 / 2 : ℝ) : ℂ)) =
          -((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2 := by push_cast; ring
      rw [he]
      ring

theorem thermalTerm_kernel (r : ℝ) (k : ℕ) (z w : ℂ) :
    inner ℂ (oneModeCoherent z) (operator (thermalTerm r k) (oneModeCoherent w)) =
      ((1 - r : ℝ) : ℂ) * Complex.exp (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2) *
        (((r : ℂ) * conj z * w) ^ k / (k.factorial : ℂ)) := by
  rw [thermalTerm, map_smul, rankOneHermitian_operator]
  change inner ℂ (oneModeCoherent z) ((thermalWeight r k : ℂ) •
    (rankOne ℂ (oneModeBasis k) (oneModeBasis k) (oneModeCoherent w))) = _
  rw [inner_smul_right, inner_right_rankOne_apply, oneModeBasis_eq_ket]
  simp only [oneModeCoherent, opticalCoherent_inner_occupationKet,
    occupationKet_inner_vector, opticalCoherent_apply]
  rw [oneModeCoeff_conj_mul]
  simp only [thermalWeight, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
  ring

theorem thermalOperator_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (z w : ℂ) :
    inner ℂ (oneModeCoherent z) (operator (thermalOperator r) (oneModeCoherent w)) =
      ((1 - r : ℝ) : ℂ) * Complex.exp
        (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2 + (r : ℂ) * conj z * w) := by
  have h := (innerSL ℂ (oneModeCoherent z)).hasSum
    ((ContinuousLinearMap.apply ℂ (Space (Fin 1)) (oneModeCoherent w)).hasSum
      ((operatorCLM (H := Space (Fin 1))).hasSum (thermalOperator_hasSum hr0 hr1)))
  change HasSum (fun k => inner ℂ (oneModeCoherent z)
    (operator (thermalTerm r k) (oneModeCoherent w))) _ at h
  simp only [thermalTerm_kernel] at h
  have he := (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * conj z * w)).mul_left
    (((1 - r : ℝ) : ℂ) * Complex.exp (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2))
  rw [← Complex.exp_eq_exp_ℂ] at he
  have hh := h.unique he
  rw [mul_assoc, ← Complex.exp_add] at hh
  exact hh

end CVQKD.Components
