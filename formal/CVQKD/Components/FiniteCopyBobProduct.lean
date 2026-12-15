import CVQKD.Components.FiniteCopyCoherent
import CVQKD.Components.FiniteCopyOptical

/-! Products of the actual Bob-only partial-bra coefficients, followed by
their proved positive probability normalization. Alice is still retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem partialBra_column_hasSum {M A C : Type*} [DecidableEq C]
    (x : Space M) (ψ : EveSpace (Occupation M) (EveSpace (Occupation A) (Space C)))
    (a : Occupation A) (e : Occupation C) :
    HasSum (fun b : Occupation M => conj (x b) * ψ b a e) ((eveBra x ψ) a e) := by
  classical
  let q : EveSpace (Occupation A) (Space C) := lp.single 2 a (occupationKet e)
  have h := (lp.summable_inner (𝕜 := ℂ) x (eveCoordinate q ψ)).hasSum
  rw [← lp.inner_eq_tsum, ← inner_eveBra] at h
  simp only [q, lp.inner_single_left, occupationKet_inner_vector,
    eveCoordinate_apply, RCLike.inner_apply'] at h
  exact h

theorem finiteCopyBobVector_coeff_hasSum (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n)
    (a : Occupation (Fin n)) (e : Occupation (ABModes n)) :
    HasSum (fun b : Occupation (Fin n) => conj (opticalCoeff (conjugateFiniteCopyOutcome n y) b) *
      componentVector n Λ (finiteCopyOccupationPair n (a,b)) e) (finiteCopyBobVector n Λ y a e) := by
  simpa only [opticalCoherent_apply, finiteCopyBobSplit_apply, finiteCopyBobVector] using
    partialBra_column_hasSum (opticalCoherent (conjugateFiniteCopyOutcome n y))
      (finiteCopyBobSplit n (componentVector n Λ)) a e

theorem oneCopyBobVector_coeff_hasSum (Λ : ParameterMatrix) (y : Outcome 1)
    (a : Occupation (Fin 1)) (e : Occupation (ABModes 1)) :
    HasSum (fun b : Occupation (Fin 1) => conj (opticalCoeff (conjugateOneCopyOutcome y) b) *
      componentVector 1 Λ (oneCopyOccupationPair (a,b)) e) (oneCopyBobVector Λ y a e) := by
  simpa only [opticalCoherent_apply, oneCopyBobSplit_apply, oneCopyBobVector] using
    partialBra_column_hasSum (opticalCoherent (conjugateOneCopyOutcome y))
      (oneCopyBobSplit (componentVector 1 Λ)) a e

theorem finiteCopyBobVector_coeff_product (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n)
    (a : Occupation (Fin n)) (e : Occupation (ABModes n)) :
    finiteCopyBobVector n Λ y a e = ∏ i : Fin n,
      oneCopyBobVector Λ (recordCopy n y i) (outcomeOccupationCopies n a i) (copyOccupationCopies n e i) := by
  have h := finiteCopyBobVector_coeff_hasSum n Λ y a e
  have hi (i : Fin n) := oneCopyBobVector_coeff_hasSum Λ (recordCopy n y i)
    (outcomeOccupationCopies n a i) (copyOccupationCopies n e i)
  have hp := (outcomeOccupationCopies n).hasSum_iff.mpr
    (finiteProduct_hasSum_complex n _ _ hi)
  apply h.unique
  convert hp using 1
  ext b
  rw [opticalCoeff_record_product n, componentVector_coeff_finiteProduct n hn Λ hΛ]
  simp only [Function.comp_def, conjugateFiniteCopyOutcome_record, copyOccupationCopies_pair,
    map_prod, Finset.prod_mul_distrib]

theorem normalizedFiniteCopyBobVector_coeff_product (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n)
    (a : Occupation (Fin n)) (e : Occupation (ABModes n)) :
    normalizedFiniteCopyBobVector n Λ y a e = ∏ i : Fin n,
      normalizedOneCopyBobVector Λ (recordCopy n y i)
        (outcomeOccupationCopies n a i) (copyOccupationCopies n e i) := by
  simp only [normalizedFiniteCopyBobVector, normalizedOneCopyBobVector,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [bobNormalizationCoefficient_record_product n Λ hΛ y,
    finiteCopyBobVector_coeff_product n hn Λ hΛ y]
  exact (Finset.prod_mul_distrib).symm

end CVQKD.Components
