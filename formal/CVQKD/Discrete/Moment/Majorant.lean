import CVQKD.Discrete.Moment.Completion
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

theorem spectral_bessel (u : I → H) (hu : Orthonormal ℂ u) (e : H) (he : ‖e‖ = 1) :
    (∑' i, ENNReal.ofReal (‖inner ℂ e (u i)‖^2)) ≤ 1 := by
  obtain ⟨B,b,hs,hb⟩ :=
    ((orthonormal_subtype_range hu.linearIndependent.injective).mpr hu).exists_hilbertBasis_extension
  let k := fun i => (⟨u i,hs (Set.mem_range_self i)⟩ : B)
  have hk : Function.Injective k := fun i j h =>
    hu.linearIndependent.injective (congrArg Subtype.val h)
  have h := ENNReal.tsum_comp_le_tsum_of_injective hk
    (fun r => ENNReal.ofReal (‖inner ℂ (b r) e‖ ^ 2))
  rw [← hilbertBasis_norm_sq_ofReal b,he,one_pow,ENNReal.ofReal_one] at h
  refine le_trans (le_of_eq (tsum_congr fun i => ?_)) h
  rw [norm_inner_symm,hb]

variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

/-- Use only the left singular system of the original amplitude.
The domain basis can be any fixed occupation basis. -/
theorem pointwise_majorant {B K : Type*} (d : HilbertBasis K ℂ G) (b : HilbertBasis B ℂ H)
    (k : I → B) (hk : Function.Injective k) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hu : ∀ i, S (b (k i)) = (s i:ℂ) • b (k i))
    (hz : ∀ r, r ∉ Set.range k → S (b r) = 0)
    (hsup : ∀ r, S (b r) = 0 → ∀ v, inner ℂ (b r) (A v) = 0)
    {ρ : HermitianTC H} (hρ : operator ρ = A ∘L adjoint A)
    (q : J → ℝ) (hq : ∀ j, 0 < q j) (e : J → H) (ho : Orthonormal ℂ e)
    (he : ∀ j, operator ρ (e j) = (q j:ℂ) • e j)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ)
    {f g : ℝ → ℝ} (h : ResidualBound f g) :
    (∑' a, ENNReal.ofReal (‖(jointAmplitude hS A - A) (d a)‖^2)) ≤
      (∑' i, ENNReal.ofReal (f (s i)) * ENNReal.ofReal (‖adjoint A (b (k i))‖^2)) +
        ∑' j, ENNReal.ofReal (g (q j)) * ENNReal.ofReal (q j) := by
  let D := jointAmplitude hS A - A
  have hsupp : Function.support (fun r => ENNReal.ofReal (‖adjoint D (b r)‖^2)) ⊆
      Set.range k := by
    intro r hr
    by_contra hn
    have h0 := hz r hn
    have ha : adjoint A (b r) = 0 := by
      apply ext_inner_right ℂ
      intro v
      rw [adjoint_inner_left,inner_zero_left]
      exact hsup r h0 v
    exact hr (by simp [D,jointAmplitude,joint_zero hS A (b r) h0,ha])
  rw [hs_flip b d,← hk.tsum_eq hsupp]
  refine le_trans (ENNReal.tsum_le_tsum fun i => row_majorant hS A hρ q hq e he ht
    (b (k i)) (hs i) (hu i) h) ?_
  rw [ENNReal.tsum_add]
  apply add_le_add le_rfl
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [ENNReal.tsum_mul_left]
  exact mul_le_of_le_one_right' (spectral_bessel _ (b.orthonormal.comp k hk) _ (ho.1 j))

end CVQKD.Discrete
