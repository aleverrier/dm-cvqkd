import CVQKD.Components.FiniteCopyBobProduct
import CVQKD.Components.FiniteColumnProducts
import CVQKD.Components.ActualEveMarginal

/-! Occupation matrix entries of the literal finite-copy Eve operators.
The identities follow from the actual pure-vector coefficients and full marginal
resolution; no Gaussianity or tensor identity is supplied as a new premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem pureEveMarginal_entry_finiteProduct {M N : Type*}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (n : ℕ) (r : Occupation M ≃ (Fin n → Occupation N))
    (ψ : EveSpace (Occupation M) (CanonicalCopy n))
    (φ : Fin n → EveSpace (Occupation N) (CanonicalCopy 1))
    (hc : ∀ d e, ψ d e = ∏ i, φ i (r d i) (copyOccupationCopies n e i))
    (a b : Occupation (ABModes n)) :
    operator (pureEveMarginal ψ) (occupationKet b) a = ∏ i,
      operator (pureEveMarginal (φ i))
        (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i) := by
  have h := occupationEntry_hasSum (pureEveMarginal_hasSum ψ) a b
  have hi (i : Fin n) := occupationEntry_hasSum (pureEveMarginal_hasSum (φ i))
    (copyOccupationCopies n a i) (copyOccupationCopies n b i)
  have hp := r.hasSum_iff.mpr (finiteProduct_hasSum_complex n _ _ hi)
  apply h.unique
  convert hp using 1
  ext d
  simp only [hc, map_prod, Finset.prod_mul_distrib, Function.comp_def]

theorem eveMarginal_entry_finiteProduct (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (a b : Occupation (ABModes n)) :
    operator (eveMarginal n Λ) (occupationKet b) a = ∏ i : Fin n,
      operator (eveMarginal 1 Λ) (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i) := by
  rw [← componentVector_eveMarginal n hn Λ hΛ]
  simp_rw [← componentVector_eveMarginal 1 (by omega) Λ hΛ]
  exact pureEveMarginal_entry_finiteProduct n (copyOccupationCopies n)
    (componentVector n Λ) (fun _ => componentVector 1 Λ)
    (componentVector_coeff_finiteProduct n hn Λ hΛ) a b

theorem bobConditional_entry_finiteProduct (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) (a b : Occupation (ABModes n)) :
    operator (bobConditional n Λ y) (occupationKet b) a = ∏ i : Fin n,
      operator (bobConditional 1 Λ (recordCopy n y i))
        (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i) := by
  rw [← normalizedFiniteCopyBobVector_eveMarginal n Λ hΛ y]
  simp_rw [← normalizedOneCopyBobVector_eveMarginal Λ hΛ]
  exact pureEveMarginal_entry_finiteProduct n (outcomeOccupationCopies n)
    (normalizedFiniteCopyBobVector n Λ y) (fun i => normalizedOneCopyBobVector Λ (recordCopy n y i))
    (normalizedFiniteCopyBobVector_coeff_product n hn Λ hΛ y) a b

end CVQKD.Components
