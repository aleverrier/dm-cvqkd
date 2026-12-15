import CVQKD.Heterodyne.Resolution

/-! The full ordinary optical coherent family determines vectors and bounded
operators. Off-diagonal kernels suffice without any Gaussian classification. -/
noncomputable section
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne MeasureTheory
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem eq_zero_of_optical_inner_eq_zero (v : Space M)
    (h : ∀ α : Amplitudes M, inner ℂ (opticalCoherent α) v = 0) : v = 0 := by
  have hi := integral_opticalAmplitude_norm_sq v
  simp only [opticalAmplitude, h, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0),
    integral_zero] at hi
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

theorem eq_of_optical_inner_eq (v w : Space M)
    (h : ∀ α : Amplitudes M,
      inner ℂ (opticalCoherent α) v = inner ℂ (opticalCoherent α) w) : v = w := by
  apply sub_eq_zero.mp
  apply eq_zero_of_optical_inner_eq_zero
  intro α
  simp only [inner_sub_right, h, sub_self]

/-- Totality on both sides turns equality of full coherent kernels into the
actual bounded-operator identity, with no finite occupation cutoff. -/
theorem operator_eq_of_opticalKernel_eq (A B : Space M →L[ℂ] Space M)
    (h : ∀ α β : Amplitudes M,
      inner ℂ (opticalCoherent α) (A (opticalCoherent β)) =
        inner ℂ (opticalCoherent α) (B (opticalCoherent β))) : A = B := by
  have hc (β : Amplitudes M) : A (opticalCoherent β) = B (opticalCoherent β) :=
    eq_of_optical_inner_eq _ _ (fun α => h α β)
  have ha (v : Space M) : A.adjoint v = B.adjoint v := by
    apply eq_of_optical_inner_eq
    intro β
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      hc β]
  have hab : A.adjoint = B.adjoint := ContinuousLinearMap.ext ha
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    congrArg ContinuousLinearMap.adjoint hab

end CVQKD.Components
