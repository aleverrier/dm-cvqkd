import CVQKD.Discrete.Radial.Units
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

variable (S : H →L[ℂ] H) (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H)

include hs

theorem raised_norm (a : ℕ) (x : H) : ‖(S^a) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),← adjoint_inner_right,power_adjoint,unraise_power S hs,
    norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem peel_energy (a : ℕ) (x : H) :
    ‖peel S a x‖^2 = ‖((adjoint S)^a) x‖^2 - ‖((adjoint S)^(a+1)) x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),← matrixUnit_inner S hs,matrixUnit_telescope,inner_sub_right,
    map_sub,← adjoint_inner_left (S^a),← adjoint_inner_left (S^(a+1)),power_adjoint,power_adjoint,
    norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem peel_total (K : ℕ) (x : H) :
    (∑ a : Fin K, ‖peel S a x‖^2) = ‖x‖^2 - ‖((adjoint S)^K) x‖^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => ‖peel S a x‖^2)]
  simp_rw [peel_energy S hs]
  rw [Finset.sum_range_sub' (fun a => ‖((adjoint S)^a) x‖^2)]
  simp

theorem unit_total (K m : ℕ) (x : H) :
    (∑ a : Fin K, ‖matrixUnit S m a x‖^2) ≤ ‖x‖^2 := by
  simp only [matrixUnit,comp_apply,raised_norm S hs,peel_total S hs]
  exact sub_le_self _ (sq_nonneg _)

theorem matrix_element_bound (K q : ℕ) (x y : H) :
    (∑ i : Fin K × Fin q, ‖inner ℂ y (matrixUnit S i.1 i.2 x)‖^2) ≤ ‖y‖^2 * ‖x‖^2 := by
  have hh (k : ℕ) (z : H) : (∑ i : Fin k, ‖peel S i z‖^2) ≤ ‖z‖^2 := by
    rw [peel_total S hs]; exact sub_le_self _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul (hh K y) (hh q x)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [matrixUnit_inner S hs, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) _ _) 2

end CVQKD.Discrete
