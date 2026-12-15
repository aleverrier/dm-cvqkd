import CVQKD.Components.OneModeThermal

/-! Full one-mode vectors with Bargmann functions exp(tz) z^k / √(k!).
The power series is handled in the existing occupation Hilbert space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

abbrev Mode := Space (Fin 1)

def rootFac (k : ℕ) : ℝ := Real.sqrt k.factorial

theorem rootFac_pos (k : ℕ) : 0 < rootFac k :=
  Real.sqrt_pos.mpr (by exact_mod_cast k.factorial_pos)

theorem rootFac_ne (k : ℕ) : (rootFac k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rootFac_pos k).ne'

theorem rootFac_sq (k : ℕ) : rootFac k ^ 2 = k.factorial :=
  Real.sq_sqrt (by positivity)

theorem rootFac_sq_cast (k : ℕ) : (rootFac k : ℂ) ^ 2 = k.factorial := by
  exact_mod_cast rootFac_sq k

/-- Entire evaluation, with the conjugation on the bra amplitude. -/
def bargmann (z : ℂ) : Mode →L[ℂ] ℂ :=
  (Real.exp (‖z‖ ^ 2 / 2) : ℂ) • innerSL ℂ (oneModeCoherent (conj z))

theorem bargmann_apply (z : ℂ) (v : Mode) : bargmann z v =
    (Real.exp (‖z‖ ^ 2 / 2) : ℂ) * inner ℂ (oneModeCoherent (conj z)) v := rfl

theorem bargmann_ext {u v : Mode} (h : ∀ z, bargmann z u = bargmann z v) : u = v := by
  apply eq_of_optical_inner_eq
  intro α
  have he := h (conj (α 0))
  rw [bargmann_apply, bargmann_apply] at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (‖conj (α 0)‖ ^ 2 / 2)))
  simpa only [oneModeCoherent, starRingEnd_self_apply, oneModeAmplitude_eq] using he

theorem bargmann_coherent (z t : ℂ) : bargmann z (oneModeCoherent t) =
    Complex.exp (-((‖t‖ ^ 2 : ℝ) : ℂ) / 2 + z * t) := by
  rw [bargmann_apply, oneModeCoherent_inner, Complex.ofReal_exp, ← Complex.exp_add,
    starRingEnd_self_apply, RCLike.norm_conj]
  congr 1
  push_cast
  ring

theorem bargmann_basis (z : ℂ) (k : ℕ) :
    bargmann z (oneModeBasis k) = z ^ k / (rootFac k : ℂ) := by
  rw [bargmann_apply, oneModeBasis_eq_ket, oneModeCoherent, opticalCoherent_inner_occupationKet]
  simp only [opticalCoeff, exponentialCoeff, occupationWeight, occupationFactorial_prod,
    Fin.prod_univ_one, oneCopyAlice_norm_sq, oneModeAmplitude_apply, oneOccupation_apply,
    map_mul, map_div₀, map_pow, Complex.conj_ofReal, starRingEnd_self_apply, RCLike.norm_conj]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_div, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]
  rfl

/-- Coefficients of an untruncated creation exponential on the kth number ket. -/
def raiseCoeff (t : ℂ) (i k : ℕ) : ℂ :=
  if k ≤ i then (rootFac i : ℂ) / rootFac k * (t ^ (i - k) / (i - k).factorial) else 0

theorem raiseCoeff_norm_sq (t : ℂ) (k n : ℕ) :
    ‖raiseCoeff t (n + k) k‖ ^ 2 = ((n + k).choose k : ℝ) *
      (‖t‖ ^ 2) ^ n / n.factorial := by
  have hf : ((n + k).factorial : ℝ) = ((n + k).choose k : ℝ) * n.factorial * k.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n k).symm
  simp only [raiseCoeff, if_pos (Nat.le_add_left k n), Nat.add_sub_cancel, norm_mul,
    norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    mul_pow, div_pow, sq_abs, rootFac_sq, hf]
  rw [← pow_mul, mul_comm n 2, pow_mul]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem raiseCoeff_summable (t : ℂ) (k : ℕ) :
    Summable (fun i => ‖raiseCoeff t i k‖ ^ 2) := by
  apply (summable_nat_add_iff k).mp
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((Real.summable_pow_div_factorial (2 * ‖t‖ ^ 2)).mul_left (2 ^ k))
  rw [raiseCoeff_norm_sq, mul_pow, ← mul_div_assoc, ← mul_assoc, ← pow_add, add_comm k]
  have h : ((n + k).choose k : ℝ) ≤ 2 ^ (n + k) := by
    exact_mod_cast Nat.choose_le_two_pow (n + k) k
  gcongr

def raisedKet (t : ℂ) (k : ℕ) : Mode :=
  oneModeBasis.repr.symm ⟨fun i => raiseCoeff t i k,
    memℓp_gen (by simpa using raiseCoeff_summable t k)⟩

theorem inner_raisedKet (t : ℂ) (i k : ℕ) :
    inner ℂ (oneModeBasis i) (raisedKet t k) = raiseCoeff t i k := by
  rw [← oneModeBasis.repr_apply_apply, raisedKet, LinearIsometryEquiv.apply_symm_apply]

theorem bargmann_raisedKet (z t : ℂ) (k : ℕ) :
    bargmann z (raisedKet t k) = Complex.exp (t * z) * (z ^ k / (rootFac k : ℂ)) := by
  have h := (bargmann z).hasSum (oneModeBasis.hasSum_repr (raisedKet t k))
  simp only [HilbertBasis.repr_apply_apply, inner_raisedKet, map_smul, smul_eq_mul,
    bargmann_basis] at h
  apply h.unique
  have hzero : (∑ i ∈ Finset.range k, raiseCoeff t i k * (z ^ i / (rootFac i : ℂ))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [raiseCoeff, not_le.mpr (Finset.mem_range.mp hi)]
  have he := (NormedSpace.expSeries_div_hasSum_exp (t * z)).mul_right (z ^ k / (rootFac k : ℂ))
  rw [← Complex.exp_eq_exp_ℂ] at he
  have hm (n : ℕ) : raiseCoeff t (n + k) k * (z ^ (n + k) / (rootFac (n + k) : ℂ)) =
      (t * z) ^ n / n.factorial * (z ^ k / (rootFac k : ℂ)) := by
    rw [raiseCoeff, if_pos (Nat.le_add_left k n), Nat.add_sub_cancel, mul_pow, pow_add]
    field_simp [rootFac_ne (n + k), rootFac_ne k]
  have hh := (hasSum_nat_add_iff (f := fun i => raiseCoeff t i k *
    (z ^ i / (rootFac i : ℂ))) k).mp (by simp_rw [hm]; exact he)
  simpa only [hzero, add_zero] using hh

end CVQKD.Discrete
