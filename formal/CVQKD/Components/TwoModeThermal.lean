import CVQKD.Components.TwoModeSpace

/-! The literal full two-mode thermal diagonal and its coherent-vector action.
All series converge in the existing genuine trace norm, including zero ratios. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass
  CVQKD.TraceClass.HermitianTC InnerProductSpace

def twoModeThermalWeight (r₁ r₂ : ℝ) (k : ℕ × ℕ) : ℝ :=
  (1 - r₁) * (1 - r₂) * r₁ ^ k.1 * r₂ ^ k.2

theorem twoModeThermalWeight_eq (r₁ r₂ : ℝ) (k : ℕ × ℕ) :
    twoModeThermalWeight r₁ r₂ k = thermalWeight r₁ k.1 * thermalWeight r₂ k.2 := by
  unfold twoModeThermalWeight thermalWeight
  ring

theorem twoModeThermalWeight_nonneg {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (k : ℕ × ℕ) :
    0 ≤ twoModeThermalWeight r₁ r₂ k := by
  rw [twoModeThermalWeight_eq]
  exact mul_nonneg (thermalWeight_nonneg h₁₀ h₁₁ _) (thermalWeight_nonneg h₂₀ h₂₁ _)

theorem twoModeThermalWeight_hasSum {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    HasSum (twoModeThermalWeight r₁ r₂) 1 := by
  have h₁ := thermalWeight_hasSum h₁₀ h₁₁
  have h₂ := thermalWeight_hasSum h₂₀ h₂₁
  have hs := h₁.summable.mul_of_nonneg h₂.summable
    (thermalWeight_nonneg h₁₀ h₁₁) (thermalWeight_nonneg h₂₀ h₂₁)
  change HasSum (fun k => twoModeThermalWeight r₁ r₂ k) 1
  simp_rw [twoModeThermalWeight_eq]
  simpa only [one_mul] using h₁.mul h₂ hs

def twoModeThermalTerm (r₁ r₂ : ℝ) (k : ℕ × ℕ) : HermitianTC (Space (ABModes 1)) :=
  twoModeThermalWeight r₁ r₂ k • rankOneHermitian (twoModeBasis k)

theorem twoModeThermalTerm_positive {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (k : ℕ × ℕ) :
    Positive (twoModeThermalTerm r₁ r₂ k) :=
  (rankOneHermitian_positive _).smul (twoModeThermalWeight_nonneg h₁₀ h₁₁ h₂₀ h₂₁ k)

theorem twoModeThermalTerm_trace (r₁ r₂ : ℝ) (k : ℕ × ℕ) :
    realTrace (twoModeThermalTerm r₁ r₂ k) = twoModeThermalWeight r₁ r₂ k := by
  simp only [twoModeThermalTerm, map_smul, rankOneHermitian_trace, twoModeBasis_norm,
    one_pow, smul_eq_mul, mul_one]

theorem twoModeThermalTerm_integrable {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    Integrable (twoModeThermalTerm r₁ r₂) Measure.count := by
  apply integrable_count_iff.mpr
  have he (k : ℕ × ℕ) : ‖twoModeThermalTerm r₁ r₂ k‖ = twoModeThermalWeight r₁ r₂ k := by
    change traceNorm _ = _
    rw [(twoModeThermalTerm_positive h₁₀ h₁₁ h₂₀ h₂₁ k).traceNorm_eq,
      twoModeThermalTerm_trace]
  simpa only [he] using (twoModeThermalWeight_hasSum h₁₀ h₁₁ h₂₀ h₂₁).summable

def twoModeThermalOperator (r₁ r₂ : ℝ) : HermitianTC (Space (ABModes 1)) :=
  densityIntegral (twoModeThermalTerm r₁ r₂) Measure.count

theorem twoModeThermalOperator_positive {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    Positive (twoModeThermalOperator r₁ r₂) :=
  densityIntegral_positive (twoModeThermalTerm_integrable h₁₀ h₁₁ h₂₀ h₂₁)
    (Filter.Eventually.of_forall (twoModeThermalTerm_positive h₁₀ h₁₁ h₂₀ h₂₁))

theorem twoModeThermalOperator_hasSum {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    HasSum (twoModeThermalTerm r₁ r₂) (twoModeThermalOperator r₁ r₂) :=
  densityIntegral_count_hasSum (twoModeThermalTerm_integrable h₁₀ h₁₁ h₂₀ h₂₁)
    (twoModeThermalTerm_positive h₁₀ h₁₁ h₂₀ h₂₁)

theorem twoModeThermalOperator_trace {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    realTrace (twoModeThermalOperator r₁ r₂) = 1 := by
  have h := traceCLM.hasSum (twoModeThermalOperator_hasSum h₁₀ h₁₁ h₂₀ h₂₁)
  change HasSum (fun k => realTrace (twoModeThermalTerm r₁ r₂ k)) _ at h
  simp only [twoModeThermalTerm_trace] at h
  exact h.unique (twoModeThermalWeight_hasSum h₁₀ h₁₁ h₂₀ h₂₁)

theorem twoModeThermalOperator_eigen {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (k : ℕ × ℕ) :
    operator (twoModeThermalOperator r₁ r₂) (twoModeBasis k) =
      (twoModeThermalWeight r₁ r₂ k : ℂ) • twoModeBasis k := by
  have h := (ContinuousLinearMap.apply ℂ (Space (ABModes 1)) (twoModeBasis k)).hasSum
    ((operatorCLM (H := Space (ABModes 1))).hasSum
      (twoModeThermalOperator_hasSum h₁₀ h₁₁ h₂₀ h₂₁))
  change HasSum (fun j => operator (twoModeThermalTerm r₁ r₂ j) (twoModeBasis k)) _ at h
  have he (j : ℕ × ℕ) : operator (twoModeThermalTerm r₁ r₂ j) (twoModeBasis k) =
      if j = k then (twoModeThermalWeight r₁ r₂ k : ℂ) • twoModeBasis k else 0 := by
    rw [twoModeThermalTerm, map_smul, rankOneHermitian_operator, smul_apply,
      rankOne_apply, twoModeBasis_inner]
    by_cases hj : j = k
    · subst j; simp
    · simp [hj]
  simp only [he] at h
  exact h.unique (hasSum_ite_eq k _)

theorem twoModeThermalOperator_coeff {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1)
    (x : Space (ABModes 1)) (k : ℕ × ℕ) :
    operator (twoModeThermalOperator r₁ r₂) x (twoOccupation k) =
      (twoModeThermalWeight r₁ r₂ k : ℂ) * x (twoOccupation k) := by
  rw [← occupationKet_inner_vector (twoOccupation k) (operator (twoModeThermalOperator r₁ r₂) x)]
  rw [← twoModeBasis_eq_ket, ← ContinuousLinearMap.adjoint_inner_left,
    operator_adjoint, twoModeThermalOperator_eigen h₁₀ h₁₁ h₂₀ h₂₁,
    inner_smul_left, Complex.conj_ofReal, twoModeBasis_eq_ket, occupationKet_inner_vector]

def twoModeThermalScale (r₁ r₂ : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  ((r₁ : ℂ) * u.1, (r₂ : ℂ) * u.2)

def twoModeThermalCoherentFactor (r₁ r₂ : ℝ) (u : ℂ × ℂ) : ℂ :=
  (((1 - r₁) * (1 - r₂) : ℝ) : ℂ) * Complex.exp
    (((‖twoModeAmplitude (twoModeThermalScale r₁ r₂ u)‖ ^ 2 -
      ‖twoModeAmplitude u‖ ^ 2 : ℝ) : ℂ) / 2)

theorem twoModeThermalCoeff_scale (r₁ r₂ : ℝ) (u : ℂ × ℂ) (k : ℕ × ℕ) :
    twoModeThermalCoherentFactor r₁ r₂ u *
      opticalCoeff (twoModeAmplitude (twoModeThermalScale r₁ r₂ u)) (twoOccupation k) =
      (twoModeThermalWeight r₁ r₂ k : ℂ) * opticalCoeff (twoModeAmplitude u) (twoOccupation k) := by
  simp only [twoModeThermalCoherentFactor, opticalCoeff, Complex.ofReal_exp]
  calc
    _ = (((1 - r₁) * (1 - r₂) : ℝ) : ℂ) *
        Complex.exp (((-‖twoModeAmplitude u‖ ^ 2 / 2 : ℝ) : ℂ)) *
        exponentialCoeff (twoModeAmplitude (twoModeThermalScale r₁ r₂ u)) (twoOccupation k) := by
      have he : Complex.exp
          (((‖twoModeAmplitude (twoModeThermalScale r₁ r₂ u)‖ ^ 2 -
            ‖twoModeAmplitude u‖ ^ 2 : ℝ) : ℂ) / 2) *
          Complex.exp (((-‖twoModeAmplitude (twoModeThermalScale r₁ r₂ u)‖ ^ 2 / 2 : ℝ) : ℂ)) =
          Complex.exp (((-‖twoModeAmplitude u‖ ^ 2 / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simpa only [mul_assoc] using congrArg (fun q : ℂ =>
        (((1 - r₁) * (1 - r₂) : ℝ) : ℂ) * q *
          exponentialCoeff (twoModeAmplitude (twoModeThermalScale r₁ r₂ u)) (twoOccupation k)) he
    _ = _ := by
      simp only [exponentialCoeff, Fintype.prod_prod_type, Fin.prod_univ_one,
        Fin.prod_univ_two, twoModeAmplitude_zero, twoModeAmplitude_one,
        twoOccupation_zero, twoOccupation_one, twoModeThermalScale, mul_pow,
        twoModeThermalWeight, Complex.ofReal_mul, Complex.ofReal_pow]
      ring

/-- A full vector identity, not merely a diagonal coherent kernel. -/
theorem twoModeThermalOperator_coherent {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (u : ℂ × ℂ) :
    operator (twoModeThermalOperator r₁ r₂) (twoModeCoherent u) =
      twoModeThermalCoherentFactor r₁ r₂ u •
        twoModeCoherent (twoModeThermalScale r₁ r₂ u) := by
  apply lp.ext
  funext d
  obtain ⟨k, rfl⟩ := twoOccupation.surjective d
  rw [twoModeThermalOperator_coeff h₁₀ h₁₁ h₂₀ h₂₁]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, twoModeCoherent, opticalCoherent_apply]
  exact (twoModeThermalCoeff_scale r₁ r₂ u k).symm

local instance : MeasurableSpace (Occupation (ABModes 1)) := ⊤

/-- Exact regrouping into the literal occupation-indexed diagonal in the frozen target. -/
theorem twoModeThermalOperator_eq_occupationDiagonal {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    twoModeThermalOperator r₁ r₂ =
      densityIntegral (fun d : Occupation (ABModes 1) =>
        ((1 - r₁) * (1 - r₂) * r₁ ^ (d (0,0)) * r₂ ^ (d (0,1))) •
          rankOneHermitian (occupationKet d)) Measure.count := by
  let f := fun d : Occupation (ABModes 1) =>
    ((1 - r₁) * (1 - r₂) * r₁ ^ (d (0,0)) * r₂ ^ (d (0,1))) •
      rankOneHermitian (occupationKet d)
  have hf (k : ℕ × ℕ) : f (twoOccupation k) = twoModeThermalTerm r₁ r₂ k := by
    simp only [f, twoModeThermalTerm, twoModeThermalWeight, twoOccupation_zero,
      twoOccupation_one, twoModeBasis_eq_ket]
  have hi : Integrable f Measure.count := by
    apply integrable_count_iff.mpr
    apply twoOccupation.summable_iff.mp
    change Summable (fun k => ‖f (twoOccupation k)‖)
    simpa only [hf] using integrable_count_iff.mp (twoModeThermalTerm_integrable h₁₀ h₁₁ h₂₀ h₂₁)
  have hp (d : Occupation (ABModes 1)) : Positive (f d) := by
    obtain ⟨k, rfl⟩ := twoOccupation.surjective d
    rw [hf]
    exact twoModeThermalTerm_positive h₁₀ h₁₁ h₂₀ h₂₁ k
  have hs : HasSum f (twoModeThermalOperator r₁ r₂) := by
    apply twoOccupation.hasSum_iff.mp
    change HasSum (fun k => f (twoOccupation k)) _
    simpa only [hf] using twoModeThermalOperator_hasSum h₁₀ h₁₁ h₂₀ h₂₁
  exact hs.unique (densityIntegral_count_hasSum hi hp)

end CVQKD.Components
