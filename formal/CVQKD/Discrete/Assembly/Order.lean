import CVQKD.Discrete.Assembly.Emission
import CVQKD.Discrete.Assembly.Jensen
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

def evalReal (x : H) (T : HermitianTC H) := (inner ℂ x (operator T x)).re

omit [CompleteSpace H] in
theorem evalReal_smul (x : H) (T : HermitianTC H) (a : ℝ) :
    evalReal x (a • T) = a * evalReal x T := by
  rw [evalReal,map_smul,smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  rfl

omit [CompleteSpace H] in
theorem evalReal_sum [Fintype I] (x : H) (T : I → HermitianTC H) :
    evalReal x (∑ i, T i) = ∑ i, evalReal x (T i) := by
  simp only [evalReal,map_sum,sum_apply,inner_sum,Complex.re_sum]

theorem evalReal_mono (x : H) {T S : HermitianTC H} (h : operator T ≤ operator S) :
    evalReal x T ≤ evalReal x S := by
  have hh := positive_diagonal_nonneg ((operator_le_iff_positive_sub _ _).mp h) x
  rw [map_sub,sub_apply,inner_sub_right,Complex.sub_re] at hh
  exact sub_nonneg.mp hh

theorem positive_of_unit (T : HermitianTC H) (h : ∀ x : H, ‖x‖ = 1 → 0 ≤ evalReal x T) :
    Positive T := by
  have hs : IsSelfAdjoint (operator T) := operator_adjoint T
  refine ⟨isSelfAdjoint_iff_isSymmetric.mp hs,fun x => ?_⟩
  change 0 ≤ (inner ℂ (operator T x) x).re
  rw [show inner ℂ (operator T x) x = inner ℂ x (operator T x) from
    (isSelfAdjoint_iff_isSymmetric.mp hs) x x]
  by_cases hx : x = 0
  · simp [hx]
  let a := ‖x‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hh := h ((a:ℂ) • x) (by simp [norm_smul,a,hx])
  rw [evalReal,map_smul,inner_smul_left,Complex.conj_ofReal,inner_smul_right,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hh
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hh ha) ha

theorem unit_order (T S : HermitianTC H) (h : ∀ x : H, ‖x‖ = 1 → evalReal x T ≤ evalReal x S) :
    operator T ≤ operator S := by
  rw [operator_le_iff_positive_sub]
  apply positive_of_unit
  intro x hx
  rw [evalReal,map_sub,sub_apply,inner_sub_right,Complex.sub_re]
  exact sub_nonneg.mpr (h x hx)

theorem evalReal_density [SeparableSpace H] (x : H) {g : X → HermitianTC H}
    (hi : Integrable g μ) (hp : ∀ᵐ t ∂μ, Positive (g t)) :
    evalReal x (densityIntegral g μ) = ∫ t, evalReal x (g t) ∂μ := by
  rw [evalReal,densityIntegral_operator hi hp,ambientIntegral_diagonal hi]
  rfl


variable {b : X → ℂ} {v : J → X → H}

omit [CompleteSpace H] in
theorem test_integrable (hv : ∀ j, MemLp (v j) 2 μ) (W : J → H →L[ℂ] H) :
    Integrable (fun t => ∑ j, ‖W j (v j t)‖^2) μ := by
  apply integrable_finsetSum
  intro j _
  have h := (W j).comp_memLp' (hv j)
  exact (memLp_two_iff_integrable_sq_norm h.1).mp h

theorem test_average (hb : MemLp b 2 μ) (hv : ∀ j, MemLp (v j) 2 μ)
    (W : J → H →L[ℂ] H) {c : ℝ} (hc : (∫ t, ‖b t‖^2 ∂μ) ≤ c) :
    ∑ j, ‖W j (∫ t, b t • v j t ∂μ)‖^2 ≤
      c * ∫ t, ∑ j, ‖W j (v j t)‖^2 ∂μ := by
  have hi (j : J) (_ : j ∈ Finset.univ) : Integrable (fun t => ‖W j (v j t)‖^2) μ := by
    have h := (W j).comp_memLp' (hv j)
    exact (memLp_two_iff_integrable_sq_norm h.1).mp h
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => coherent_test hb (hv j) (W j) hc)

def coherentArray (μ : Measure X) (b : X → ℂ) (v : J → X → H) : J → H :=
  fun j => ∫ t, b t • v j t ∂μ

theorem Instrument.mean_order [Fintype I] [SeparableSpace E]
    (D : Instrument H J E) (w : I → J → X → H)
    (hb : MemLp b 2 μ) (hw : ∀ i j, MemLp (w i j) 2 μ)
    {c : ℝ} (hc : (∫ t, ‖b t‖^2 ∂μ) ≤ c)
    {g : X → HermitianTC E} (hi : Integrable g μ) (hp : ∀ᵐ t ∂μ, Positive (g t))
    (h : ∀ᵐ t ∂μ, operator (∑ i, D.emit (fun j => w i j t)) ≤ operator (g t)) :
    operator (∑ i, D.emit (coherentArray μ b (w i))) ≤ c • operator (densityIntegral g μ) := by
  rw [← map_smul]
  apply unit_order
  intro x hx
  obtain ⟨W,hW⟩ := D.diagonal_roots hx
  have hh (a : J → H) : evalReal x (D.emit a) = ∑ j, ‖W j (a j)‖^2 := hW a
  rw [evalReal_sum,evalReal_smul,evalReal_density x hi hp]
  simp_rw [hh]
  have hsum : ∀ i ∈ Finset.univ,
      Integrable (fun t => ∑ j, ‖W j (w i j t)‖^2) μ := fun i _ => test_integrable (hw i) W
  refine le_trans (Finset.sum_le_sum fun i _ => test_average hb (hw i) W hc) ?_
  rw [← Finset.mul_sum,← integral_finsetSum _ hsum]
  have hc' : 0 ≤ c := le_trans (integral_nonneg (fun _ => sq_nonneg _)) hc
  apply mul_le_mul_of_nonneg_left _ hc'
  refine integral_mono_ae (integrable_finsetSum _ hsum) (integrable_diagonal hi x) ?_
  filter_upwards [h] with t ht
  have hd := evalReal_mono x ht
  rw [evalReal_sum] at hd
  simp only [hh] at hd
  exact hd

end CVQKD.Discrete
