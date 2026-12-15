import CVQKD.Discrete.TiltedEffect

/-! Explicit inversion on every number ket. No inverse on the whole Hilbert
space is used. Each column is a finite sum of vectors with infinite tails. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

theorem raiseCoeff_binomial (t : ℂ) {j k : ℕ} (h : k ≤ j) :
    conj (raiseCoeff t j k) / (rootFac k : ℂ) =
      (conj t) ^ (j - k) * (j.choose k : ℂ) / rootFac j := by
  have hf : (j.choose k : ℂ) * k.factorial * (j - k).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hf' : (rootFac j : ℂ) ^ 2 =
      (j.choose k : ℂ) * (rootFac k : ℂ) ^ 2 * (j - k).factorial := by
    rw [rootFac_sq_cast, rootFac_sq_cast, hf]
  rw [raiseCoeff, if_pos h, map_mul, map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal,
    map_pow, map_natCast]
  field_simp [rootFac_ne j, rootFac_ne k]
  rw [hf']
  ring

theorem bargmann_tilt_raised {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z : ℂ) (k : ℕ) :
    bargmann z (tiltEffect d w g (raisedKet (-w) k)) =
      Complex.exp (-(g : ℂ)) / d * (((z + conj w) / d) ^ k / rootFac k) := by
  rw [bargmann_tilt hd, bargmann_raisedKet, ← mul_assoc, div_mul_eq_mul_div, ← Complex.exp_add]
  have hc : -(g : ℂ) + ((z + conj w) / d) * w + -w * ((z + conj w) / d) = -g := by ring
  rw [hc]

def inverseWeight (d : ℝ) (w : ℂ) (g : ℝ) (j k : ℕ) : ℂ :=
  (Real.exp g : ℂ) * (d : ℂ) ^ (k + 1) * conj (raiseCoeff (-w) j k)

def inverseKet (d : ℝ) (w : ℂ) (g : ℝ) (j : ℕ) : Mode :=
  ∑ k ∈ Finset.range (j + 1), inverseWeight d w g j k • raisedKet (-w) k

theorem bargmann_inverse_term {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z : ℂ)
    {j k : ℕ} (h : k ≤ j) :
    inverseWeight d w g j k * bargmann z (tiltEffect d w g (raisedKet (-w) k)) =
      (z + conj w) ^ k * (-conj w) ^ (j - k) * (j.choose k : ℂ) / rootFac j := by
  have hd' := Complex.ofReal_ne_zero.mpr hd.pos.ne'
  rw [inverseWeight, bargmann_tilt_raised hd, Complex.ofReal_exp, Complex.exp_neg]
  calc
    _ = (z + conj w) ^ k * (conj (raiseCoeff (-w) j k) / (rootFac k : ℂ)) := by
      rw [pow_succ, div_pow]
      field_simp [Complex.exp_ne_zero (g : ℂ), rootFac_ne k]
    _ = _ := by rw [raiseCoeff_binomial _ h, map_neg]; ring

/-- Domain and exact action of the full inverse, one number ket at a time. -/
theorem tiltEffect_inverseKet {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (j : ℕ) :
    tiltEffect d w g (inverseKet d w g j) = oneModeBasis j := by
  apply bargmann_ext
  intro z
  simp only [inverseKet, map_sum, map_smul, smul_eq_mul, bargmann_basis]
  calc
    _ = ∑ k ∈ Finset.range (j + 1), (z + conj w) ^ k * (-conj w) ^ (j - k) *
        (j.choose k : ℂ) / rootFac j := by
      apply Finset.sum_congr rfl
      intro k hk
      exact bargmann_inverse_term hd g z (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by rw [← Finset.sum_div, ← add_pow, add_neg_cancel_right]

/-- The factor on the right of the compressed inverse is lower triangular. -/
def factorEntry (d : ℝ) (w : ℂ) (i k : ℕ) : ℂ :=
  raiseCoeff (-w) i k * (Real.sqrt d : ℂ) ^ (k + 1)

theorem inverseWeight_entry {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (i j k : ℕ) :
    inverseWeight d w g j k * raiseCoeff (-w) i k =
      (Real.exp g : ℂ) * (factorEntry d w i k * conj (factorEntry d w j k)) := by
  have hs : ((Real.sqrt d : ℂ) ^ (k + 1)) ^ 2 = (d : ℂ) ^ (k + 1) := by
    rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, ← Complex.ofReal_pow,
      Real.sq_sqrt hd.pos.le]
  simp only [inverseWeight, factorEntry, map_mul, map_pow, Complex.conj_ofReal]
  rw [← hs]
  ring

/-- The sum stops at the smaller of the two occupation indices, even if the
chosen finite embedding is larger. -/
theorem inner_inverseKet {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) {m : ℕ} (i j : Fin m) :
    inner ℂ (oneModeBasis i.val) (inverseKet d w g j.val) =
      (Real.exp g : ℂ) * ∑ k : Fin m, factorEntry d w i.val k.val *
        conj (factorEntry d w j.val k.val) := by
  simp only [inverseKet, inner_sum, inner_smul_right, inner_raisedKet, inverseWeight_entry hd]
  rw [Fin.sum_univ_eq_sum_range (fun k => factorEntry d w i.val k *
    conj (factorEntry d w j.val k)), ← Finset.mul_sum]
  congr 1
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro k _ h
  have hj : ¬ k ≤ j.val := by simp only [Finset.mem_range] at h; omega
  simp [factorEntry, raiseCoeff, hj]

end CVQKD.Discrete
