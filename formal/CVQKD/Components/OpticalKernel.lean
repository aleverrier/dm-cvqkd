import CVQKD.Components.Definitions
import CVQKD.Heterodyne.Resolution
import Mathlib.Analysis.Complex.Trigonometric

/-! Exact optical kernels of the original full coherent family. The proof
evaluates the convergent occupation-space sector series; it does not assume
a Gaussian classification or an eigenvalue formula. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder Topology
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem eval_coupling_copyMatrix (n : ℕ) (Λ : ParameterMatrix)
    (α : Amplitudes (PhysicalModes n)) :
    MvPolynomial.eval (fun i => conj (α i)) (coupling (copyMatrix n Λ)) =
      opticalCoupling n Λ α := by
  rw [coupling_copyMatrix]
  simp [MvPolynomial.smul_eval, pairPolynomial, opticalCoupling,
    Fin.sum_univ_two, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]

theorem opticalCoherent_inner_coherentSector (n k : ℕ) (Λ : ParameterMatrix)
    (α : Amplitudes (PhysicalModes n)) :
    inner ℂ (opticalCoherent α) (coherentSector n k Λ) =
      (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * opticalCoupling n Λ α ^ k / k.factorial := by
  rw [coherentSector, inner_smul_right, opticalCoherent_inner_polynomial,
    MvPolynomial.eval_pow, eval_coupling_copyMatrix]
  ring

theorem opticalCoherent_inner_unnormalizedCoherent (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (α : Amplitudes (PhysicalModes n)) :
    inner ℂ (opticalCoherent α) (unnormalizedCoherent n Λ) =
      (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * Complex.exp (opticalCoupling n Λ α) := by
  have hs := (hasSum_unnormalizedCoherent n hn Λ hΛ).mapL
    (innerSL ℂ (opticalCoherent α))
  simp only [innerSL_apply_apply, opticalCoherent_inner_coherentSector] at hs
  have he := (NormedSpace.expSeries_div_hasSum_exp (opticalCoupling n Λ α)).mul_left
    (Real.exp (-‖α‖ ^ 2 / 2) : ℂ)
  simp only [← Complex.exp_eq_exp_ℂ, ← mul_div_assoc] at he
  exact hs.unique he

/-- Full occupation-space overlap with every ordinary optical coherent bra. -/
theorem opticalCoherent_inner_normalizedCoherent (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (α : Amplitudes (PhysicalModes n)) :
    inner ℂ (opticalCoherent α) (normalizedCoherent n Λ) =
      opticalGaussianAmplitude n Λ α := by
  rw [normalizedCoherent, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    opticalCoherent_inner_unnormalizedCoherent n hn Λ hΛ]
  exact (mul_assoc _ _ _).symm

/-- Exact full optical Husimi weight; opticalMeasure supplies pi^(-4n). -/
theorem opticalCoherent_inner_normalizedCoherent_norm_sq (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (α : Amplitudes (PhysicalModes n)) :
    ‖inner ℂ (opticalCoherent α) (normalizedCoherent n Λ)‖ ^ 2 =
      normalizingDeterminant Λ ^ n *
        Real.exp (-‖α‖ ^ 2 + 2 * (opticalCoupling n Λ α).re) := by
  rw [opticalCoherent_inner_normalizedCoherent n hn Λ hΛ]
  simp only [opticalGaussianAmplitude, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.norm_exp, coherentPrefactor_sq n Λ hΛ,
    ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Off-diagonal optical kernels of the literal pure full component operator. -/
theorem normalizedCoherent_rankOne_opticalKernel (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (α β : Amplitudes (PhysicalModes n)) :
    inner ℂ (opticalCoherent α)
      (InnerProductSpace.rankOne ℂ (normalizedCoherent n Λ) (normalizedCoherent n Λ)
        (opticalCoherent β)) =
      opticalGaussianAmplitude n Λ α * conj (opticalGaussianAmplitude n Λ β) := by
  rw [InnerProductSpace.rankOne_apply, inner_smul_right,
    ← inner_conj_symm (normalizedCoherent n Λ) (opticalCoherent β),
    opticalCoherent_inner_normalizedCoherent n hn Λ hΛ,
    opticalCoherent_inner_normalizedCoherent n hn Λ hΛ]
  exact mul_comm _ _

end CVQKD.Components
