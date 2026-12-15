import CVQKD.TraceClass.Tensor
import Mathlib.Data.Matrix.Basis

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open Matrix
variable {I L J F : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype J]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The finite-input channel tensored with the identity on an arbitrary retained
Hilbert space, defined on every trace-class extension by its actual blocks. -/
def channelExtension (Phi : Matrix I I ℂ →ₗ[ℂ] Matrix L L ℂ) (T : TC (Blocks I F)) :
    TC (Blocks L F) :=
  assemble (fun l m => ∑ a, ∑ b, Phi (Matrix.single a b 1) l m • block T a b)

omit [Fintype L] in
theorem conjugation_single (A B : Matrix L I ℂ) (a b : I) (l m : L) :
    (A * Matrix.single a b (1 : ℂ) * Bᴴ) l m = A l a * conj (B m b) := by
  classical
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    ite_and, mul_ite, ite_mul]

/-- A uniform channel equality extends to all retained trace-class side
information with the same coefficients and the same matrices. -/
theorem channelExtension_finite (Phi : Matrix I I ℂ →ₗ[ℂ] Matrix L L ℂ)
    (W : J → Matrix L I ℂ) (p : J → ℂ)
    (hPhi : ∀ M, Phi M = ∑ j, p j • (W j * M * (W j)ᴴ)) (T : TC (Blocks I F)) :
    channelExtension Phi T = ∑ j, p j • localCross (W j) (W j) T := by
  apply block_ext
  intro l m
  change block (assemble _) l m = _
  rw [block_assemble]
  simp only [hPhi, Matrix.sum_apply, Matrix.smul_apply, conjugation_single,
    smul_eq_mul, Finset.sum_smul, block_sum, block_smul, block_localCross, Finset.smul_sum, smul_smul]
  calc
    _ = ∑ a, ∑ j, ∑ b, (p j * (W j l a * conj (W j m b))) • block T a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem matrix_eq_sum_units (M : Matrix I I ℂ) :
    M = ∑ a, ∑ b, M a b • Matrix.single a b (1 : ℂ) := by
  simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single M

/-- Agreement with the ordinary tensor action on every simple operator tensor. -/
theorem channelExtension_tensor (Phi : Matrix I I ℂ →ₗ[ℂ] Matrix L L ℂ)
    (M : Matrix I I ℂ) (zeta : TC F) :
    channelExtension Phi (tensorTC M zeta) = tensorTC (Phi M) zeta := by
  have hPhi : Phi M = ∑ a, ∑ b, M a b • Phi (Matrix.single a b 1) := by
    conv_lhs => rw [matrix_eq_sum_units M]
    simp only [map_sum, map_smul]
  apply block_ext
  intro l m
  change block (assemble _) l m = _
  rw [block_assemble, block_tensorTC, hPhi]
  simp only [block_tensorTC, smul_smul, Matrix.sum_apply, Matrix.smul_apply,
    Finset.sum_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

end CVQKD.TraceClass
