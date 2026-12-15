import CVQKD.Discrete.Protocol.Transfer

/-! Split a coherent amplitude before dephasing or summing the flags. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution
  CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ}


open CVQKD.TraceClass CVQKD.Invariant
variable {m l k : ℕ} {H E J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem weighted_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : H) :
    a * b * ‖x+y‖^2 ≤ (a+b) * (b*‖x‖^2 + a*‖y‖^2) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2)
    (mul_pos ha hb).le).trans ?_
  nlinarith only [sq_nonneg (b*‖x‖ - a*‖y‖)]

theorem retained_pair (A : ScoreTest n m l) (B : ScoreTest n m k)
    (hAB : ∀ r, A.accepted r ⊆ B.accepted r)
    (L : Levels m →L[ℂ] Levels m) (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ X, X.val.IsPositive → (Φ X).val.IsPositive)
    (ht : ∀ X, TraceClass.trace (Φ X) = TraceClass.trace X)
    (U : J → ModeUnitary n) (x y : Joint n H)
    (hxy : Integrable (retainedDensity A L Φ U (x+y)))
    (hx : Integrable (retainedDensity A L Φ U x)) (hy : Integrable (retainedDensity B L Φ U y))
    {a b X Y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx' : retainedMass A L Φ U x ≤ a*X) (hy' : retainedMass B L Φ U y ≤ b*Y) :
    retainedMass A L Φ U (x+y) ≤ (a+b)*(X+Y) := by
  obtain ⟨R,hr,_⟩ := branch_roots Φ hp ht
  have he (z : Outcome n) : a*b*retainedDensity A L Φ U (x+y) z ≤
      (a+b)*(b*retainedDensity A L Φ U x z + a*retainedDensity B L Φ U y z) := by
    simp only [retainedDensity,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro r _
    by_cases hz : z ∈ A.accepted r
    · simp only [Set.indicator_of_mem hz,Set.indicator_of_mem (hAB r hz),← hr,
        sampleVector,map_add]
      exact weighted_pair ha hb _ _
    · simp only [Set.indicator_of_notMem hz,mul_zero,zero_add]
      by_cases hw : z ∈ B.accepted r
      · rw [Set.indicator_of_mem hw,← hr]
        positivity
      · simp [Set.indicator_of_notMem hw]
  have hi := integral_mono (hxy.const_mul (a*b))
    (((hx.const_mul b).add (hy.const_mul a)).const_mul (a+b)) he
  rw [integral_const_mul, integral_const_mul, integral_add' (hx.const_mul b) (hy.const_mul a),
    integral_const_mul, integral_const_mul] at hi
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  have hz : a*b*retainedMass A L Φ U (x+y) ≤
      (a+b)*(b*retainedMass A L Φ U x + a*retainedMass B L Φ U y) := by
    unfold retainedMass
    have hmul := mul_le_mul_of_nonneg_left hi (show 0 ≤ (Real.pi⁻¹)^n by positivity)
    rw [mul_left_comm _ (a*b), mul_left_comm _ (a+b), mul_add,
      mul_left_comm _ b, mul_left_comm _ a] at hmul
    exact hmul
  exact hz.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hx' hb.le) (mul_le_mul_of_nonneg_left hy' ha.le))
    (add_pos ha hb).le).trans_eq (by ring))

end CVQKD.Discrete
