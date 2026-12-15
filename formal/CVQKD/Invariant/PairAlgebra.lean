import CVQKD.Invariant.SecondQuantization
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Sum

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

abbrev PairIndex := Fin 2 × Fin 2

/-- The actual four contractions, with no quotient or altered inner product. -/
def pairEmbedding (n : ℕ) : MvPolynomial PairIndex ℂ →ₐ[ℂ]
    MvPolynomial (PhysicalModes n) ℂ :=
  aeval (fun ij => pairPolynomial n ij.1 ij.2)

/-- The section C=(I₂,0) and D=(M,0), as a polynomial substitution. -/
def pairRetraction (n : ℕ) : MvPolynomial (PhysicalModes n) ℂ →ₐ[ℂ]
    MvPolynomial PairIndex ℂ :=
  aeval (Sum.elim (fun ri => if ri.1.val = ri.2.val then 1 else 0)
    (fun rj => if h : rj.1.val < 2 then X (⟨rj.1.val, h⟩, rj.2) else 0))

theorem pairRetraction_pairPolynomial (n : ℕ) (hn : 2 ≤ n) (i j : Fin 2) :
    pairRetraction n (pairPolynomial n i j) = X (i, j) := by
  simp only [pairPolynomial, map_sum, map_mul, pairRetraction, aeval_X, Sum.elim_inl,
    Sum.elim_inr]
  rw [Finset.sum_eq_single (Fin.castLE hn i)]
  · simp [Fin.castLE, i.isLt]
  · intro r _ hr
    have h : r.val ≠ i.val := fun h => hr (Fin.ext h)
    simp [h]
  · simp

theorem pairRetraction_leftInverse (n : ℕ) (hn : 2 ≤ n) :
    (pairRetraction n).comp (pairEmbedding n) = AlgHom.id ℂ _ := by
  ext ij : 1
  simp only [AlgHom.comp_apply, pairEmbedding, aeval_X, AlgHom.id_apply]
  exact pairRetraction_pairPolynomial n hn ij.1 ij.2

theorem pairEmbedding_injective (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (pairEmbedding n) := by
  apply Function.LeftInverse.injective (f := pairEmbedding n) (g := pairRetraction n)
  intro p
  exact AlgHom.congr_fun (pairRetraction_leftInverse n hn) p

theorem pairEmbedding_monomial (n : ℕ) (m : PairMultiplicity) :
    pairEmbedding n (monomial (Finsupp.equivFunOnFinite.symm m) 1) =
      ∏ ij : PairIndex, pairPolynomial n ij.1 ij.2 ^ m ij := by
  simp only [pairEmbedding, aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- Independence of the actual Fock vectors in all degrees simultaneously.
This is not orthonormality. The hypothesis n≥2 is essential. -/
theorem pairMonomial_linearIndependent (n : ℕ) (hn : 2 ≤ n) :
    LinearIndependent ℂ (pairMonomial n) := by
  have h := (basisMonomials PairIndex ℂ).linearIndependent
  have h₁ := h.map' (pairEmbedding n).toLinearMap
    (LinearMap.ker_eq_bot.mpr (pairEmbedding_injective n hn))
  have h₂ := h₁.map' polynomialVector (LinearMap.ker_eq_bot.mpr polynomialVector_injective)
  have h₃ := h₂.comp Finsupp.equivFunOnFinite.symm Finsupp.equivFunOnFinite.symm.injective
  convert! h₃ using 1
  funext m
  simp only [Function.comp_def, coe_basisMonomials, AlgHom.toLinearMap_apply,
    pairEmbedding_monomial, pairMonomial]

end CVQKD.Invariant
