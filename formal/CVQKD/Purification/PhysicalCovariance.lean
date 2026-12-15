import CVQKD.Purification.PhysicalEmbedding
import CVQKD.Purification.TensorAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct Kronecker
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix

/-- The existing passive action is literally W tensor conjugate W after the
explicit mode permutation, on the complete physical Hilbert space. -/
theorem passiveAction_regroup (n : ℕ) (U : ModeUnitary n) (x : PhysicalSpace n) :
    modeRename (regroupABCopy n) (passiveAction n U x) =
      secondQuantization (blockUnitary (abUnitary n U) (Matrix.UnitaryGroup.map_star (abUnitary n U)))
        (modeRename (regroupABCopy n) x) := by
  refine (polynomialVector_denseRange (M := PhysicalModes n)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [regroupedPassive_polynomial, modeRename_polynomial, secondQuantization_polynomial]
  rfl

theorem physicalPairKet_action (n K : ℕ) (U : ModeUnitary n)
    (cd : ABIndex n K × ABIndex n K) :
    passiveAction n U (physicalPairKet n K cd) =
      ∑ ab : ABIndex n K × ABIndex n K,
        (abCutoffRepresentation n K U ab.1 cd.1 * conj (abCutoffRepresentation n K U ab.2 cd.2)) •
          physicalPairKet n K ab := by
  have hcopy (a b : ABIndex n K) :
      cutoffUnitary (ABModes n) K (Matrix.UnitaryGroup.map_star (abUnitary n U)) a b =
        conj (abCutoffRepresentation n K U a b) := by
    change cutoffUnitary (ABModes n) K (Matrix.UnitaryGroup.map_star (abUnitary n U)) a b =
      conj (cutoffUnitary (ABModes n) K (abUnitary n U) a b)
    simpa only [cutoffUnitary_apply] using
      secondQuantization_conjugate_ket (abUnitary n U) a.val b.val
  apply (modeRename (regroupABCopy n)).injective
  rcases cd with ⟨c,d⟩
  rw [passiveAction_regroup, physicalPairKet_regroup, secondQuantization_block_kets,
    secondQuantization_cutoff_ket (ABModes n) K _ c,
    secondQuantization_cutoff_ket (ABModes n) K _ d]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
    map_sum, map_smul, Fintype.sum_prod_type, physicalPairKet_regroup, hcopy]
  rw [Finset.sum_comm]
  rfl

theorem physicalEmbed_passive_mulVec (n K : ℕ) (U : ModeUnitary n)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    passiveAction n U (physicalEmbed n K x) = physicalEmbed n K
      (WithLp.toLp 2 (((abCutoffRepresentation n K U).val ⊗ₖ
        (abCutoffRepresentation n K U).val.map (starRingEnd ℂ)) *ᵥ x)) := by
  rw [physicalEmbed_eq_sum, physicalEmbed_eq_sum]
  simp only [map_sum, map_smul, physicalPairKet_action, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ab _
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro cd _
  congr 1
  ring

/-- Covariance of the literal finite vectorization in the actual four-species
Hilbert space, without assuming the matrix or the vector is invariant. -/
theorem physical_vec_covariance (n K : ℕ) (U : ModeUnitary n)
    (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    passiveAction n U (physicalEmbed n K (vec C)) =
      physicalEmbed n K (vec ((abCutoffRepresentation n K U).val * C *
        (abCutoffRepresentation n K U).valᴴ)) := by
  rw [physicalEmbed_passive_mulVec, vec_covariance]

end CVQKD.Purification
