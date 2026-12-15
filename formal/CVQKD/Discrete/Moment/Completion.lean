import CVQKD.Discrete.Moment.Rows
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

/-- Complete a positive spectral family to a Hilbert basis. The extra
vectors are annihilated by the original operator, even if its positive
eigenvalues accumulate at zero. -/
theorem complete_spectral {ρ : HermitianTC H} (p : I → ℝ) (u : I → H)
    (hu : Orthonormal ℂ u) (ht : HasSum (fun i => p i • rankOneHermitian (u i)) ρ) :
    ∃ (B : Set H) (b : HilbertBasis B ℂ H) (k : I → B),
      Function.Injective k ∧ (∀ i, b (k i) = u i) ∧
        ∀ r, r ∉ Set.range k → operator ρ (b r) = 0 := by
  obtain ⟨B,b,hs,hb⟩ :=
    ((orthonormal_subtype_range hu.linearIndependent.injective).mpr hu).exists_hilbertBasis_extension
  let k := fun i => (⟨u i,hs (Set.mem_range_self i)⟩ : B)
  have he (i : I) : b (k i) = u i := by rw [hb]
  refine ⟨B,b,k,fun i j h => hu.linearIndependent.injective (congrArg Subtype.val h),he,?_⟩
  intro r hr
  have hh (i : I) : inner ℂ (u i) (b r) = 0 := by
    rw [← he i]
    exact b.orthonormal.inner_eq_zero (fun h => hr ⟨i,h⟩)
  have h := spectral_action p u ht (b r)
  simp only [hh,zero_smul,smul_zero] at h
  exact h.unique hasSum_zero

/-- Hilbert–Schmidt comparison expressed entirely on the output space. -/
theorem hs_flip (b : HilbertBasis I ℂ H) (d : HilbertBasis J ℂ G) (D : G →L[ℂ] H) :
    (∑' j, ENNReal.ofReal (‖D (d j)‖^2)) =
      ∑' i, ENNReal.ofReal (‖adjoint D (b i)‖^2) := by
  simp_rw [hilbertBasis_norm_sq_ofReal b,hilbertBasis_norm_sq_ofReal d]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun i => tsum_congr fun j => by
    rw [adjoint_inner_right,norm_inner_symm]


/-- Any additive scalar majorant for the exact squared residual factor
can be used. The marginal-only estimate is one possible choice. -/
def ResidualBound (f g : ℝ → ℝ) : Prop :=
  ∀ s q : ℝ, 0 < s → 0 < q → (q / (s+q))^2 ≤ f s + g q

variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem row_majorant {ρ : HermitianTC H} (hρ : operator ρ = A ∘L adjoint A)
    (q : J → ℝ) (hq : ∀ j, 0 < q j) (e : J → H)
    (he : ∀ j, operator ρ (e j) = (q j:ℂ) • e j)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ)
    (u : H) {s : ℝ} (hs : 0 < s) (hu : S u = (s:ℂ) • u)
    {f g : ℝ → ℝ} (h : ResidualBound f g) :
    ENNReal.ofReal (‖adjoint (jointAmplitude hS A - A) u‖^2) ≤
      ENNReal.ofReal (f s) * ENNReal.ofReal (‖adjoint A u‖^2) +
      ∑' j, (ENNReal.ofReal (g (q j)) * ENNReal.ofReal (q j)) *
        ENNReal.ofReal (‖inner ℂ (e j) u‖^2) := by
  obtain ⟨z,hz,hz'⟩ := row_residual hS A u hs hu
  have hn := spectral_norm A hρ q (fun j => (hq j).le) e ht
  rw [map_sub,jointAmplitude,adjoint_adjoint,sub_apply,norm_sub_rev,hz,hn,hn,
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  have hc : A (adjoint A (e j)) = (q j:ℂ) • e j := by rw [← comp_apply,← hρ,he]
  rw [hz' (e j) (q j) (hq j).le hc,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,ENNReal.ofReal_mul (sq_nonneg _)]
  have hm := (ENNReal.ofReal_le_ofReal (h s (q j) hs (hq j))).trans
    ENNReal.ofReal_add_le
  refine le_trans (mul_le_mul' le_rfl (mul_le_mul' hm le_rfl)) ?_
  exact le_of_eq (by ring)

end CVQKD.Discrete
