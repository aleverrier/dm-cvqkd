import CVQKD.Discrete.Protocol.Transport
import CVQKD.Discrete.Protocol.Expansion
import CVQKD.Discrete.Protocol.Boundary

/-! The full physical bad-score estimate for any measurable part of
the compact coherent resolution. The coefficient norm remains local. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution
  CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ} (T : OpticalTilt)

open CVQKD.TraceClass

theorem OpticalTilt.weight_identity (n : ℕ) {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    ‖T.weight n X‖ ^ 2 * T.D X ^ n = 1 := by
  have hd := T.D_pos hX
  unfold OpticalTilt.weight
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,← pow_mul, Nat.mul_comm, pow_mul,
    inv_pow,Real.sq_sqrt hd.le,← mul_pow,inv_mul_cancel₀ hd.ne',one_pow]

def OpticalTilt.bad (n : ℕ) (P u : ℝ) : Set ParameterMatrix :=
  {X | Real.exp (P+u) ≤ T.J^2 * T.D X^(n-4)}

theorem OpticalTilt.measurable_bad (n : ℕ) (P u : ℝ) : MeasurableSet (T.bad n P u) :=
  measurableSet_le measurable_const (measurable_const.mul (T.D_measurable.pow_const _))

theorem OpticalTilt.bad_bound (hn : 4 ≤ n) {S : Set ParameterMatrix}
    (hS : MeasurableSet S) (hin : S ⊆ matrixBall)
    (b : ParameterMatrix → ℂ) (hb : IntegrableOn b S (manuscriptMeasure n))
    (h2 : IntegrableOn (fun X => ‖b X‖ ^ 2) S (manuscriptMeasure n))
    (P u : ℝ) (hbad : S ⊆ T.bad n P u) :
    twoModeForm T.s T.h T.a (physicalEveEquiv n
      (∫ X in S, b X • normalizedCoherent n X ∂manuscriptMeasure n)) ≤
      Real.exp (-(P+u)) * ∫ X in S, ‖b X‖^2 ∂manuscriptMeasure n := by
  have ha : ∀ᵐ X ∂(manuscriptMeasure n).restrict S, X ∈ matrixBall :=
    (ae_restrict_mem hS).mono (fun _ hx => hin hx)
  have hn0 : 0 < n := by omega
  rw [T.transform_superposition hn0 ha hb, ← integral_const_mul]
  apply transported_synthesis T.F T.j T.continuous.measurable T.j_measurable (T.push hn hS hin)
    (normalizedCoherent n) (ambient_bessel hn) (fun X => b X * T.weight n X)
    (T.integrable_image hn0 ha hb) _ (Integrable.const_mul h2 _)
  filter_upwards [ae_restrict_mem hS] with X hX
  have hx := hin hX
  have hw : ‖T.weight n X‖^2 ≤ Real.exp (-(P+u)) * (T.j X : ℝ) := by
    apply score_weight (n-4) (T.D_pos hx) _ (T.jacobian hx)
    · rw [Real.exp_neg, ← div_eq_inv_mul]
      exact (one_le_div (Real.exp_pos _)).mpr (hbad hX)
    · rw [Nat.sub_add_cancel hn]
      exact T.weight_identity n hx
  refine ⟨by positivity, ?_⟩
  rw [norm_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (by ring)

variable {m l K : ℕ} {η : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

def scoreTilt (A : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : A.a ^ 2 ≤ A.h) :
    OpticalTilt := ⟨A.a,A.h,s,ha,hs⟩

def piece (n : ℕ) (η : ℝ) (b : ParameterMatrix → ℂ) (S : Set ParameterMatrix) :=
  ∫ X in S, b X • normalizedCoherent n X ∂truncatedMeasure n η

/-- Actual flagged comparison, with no cutoff or symmetry premise on ψ. -/
theorem closed_recovered_two_mode (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s)
    (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m)
    (hL : T.DiskBound s L) (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (ψ : Joint n (CanonicalCopy n)) :
    Integrable (retainedDensity T L (recoveryChannel n K ρ e₀)
      (fixedEnsemble n K).unitary ψ) ∧
    retainedMass T L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary ψ ≤
      Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ :=
  closed_integrated_two_mode T hs ha L hL (recoveryChannel n K ρ e₀)
    (recoveryChannel_positive ρ hρ hk e₀ he₀) (recoveryChannel_trace ρ hρ hk e₀ he₀)
    (fixedEnsemble n K).unitary ψ


theorem physical_transfer (hn : 4 ≤ n) (hη : η < 1)
    (A : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : A.a ^ 2 ≤ A.h)
    (L : Levels m →L[ℂ] Levels m) (hL : A.DiskBound s L)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : TraceClass.sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (b : ParameterMatrix → ℂ) (hb : Integrable b (truncatedMeasure n η))
    (h2 : Integrable (fun X => ‖b X‖ ^ 2) (truncatedMeasure n η))
    (u : ℝ) {S : Set ParameterMatrix} (hS : MeasurableSet S)
    (hbad : S ∩ truncatedDomain η ⊆ (scoreTilt A hs ha).bad n (A.exponent s) u) :
    retainedMass A L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
      (physicalEveEquiv n (piece n η b S)) ≤
      Real.exp (-u) * ∫ X in S, ‖b X‖ ^ 2 ∂truncatedMeasure n η := by
  refine (closed_recovered_two_mode A hs ha L hL ρ hρ hk e₀ he₀ _).2.trans ?_
  have hi : ((manuscriptMeasure n).restrict (S ∩ truncatedDomain η)) =
      (truncatedMeasure n η).restrict S := (Measure.restrict_restrict hS).symm
  have h := (scoreTilt A hs ha).bad_bound hn (hS.inter (measurableSet_truncatedDomain η))
    (inter_subset_right.trans (truncatedDomain_subset_matrixBall hη)) b
    (by rw [IntegrableOn, hi]; exact hb.restrict)
    (by rw [IntegrableOn, hi]; exact h2.restrict) (A.exponent s) u hbad
  rw [hi] at h
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos (A.exponent s)).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, show A.exponent s + -(A.exponent s + u) = -u by ring]

end CVQKD.Discrete
