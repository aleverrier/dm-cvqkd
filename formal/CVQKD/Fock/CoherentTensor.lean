import CVQKD.Fock.Coherent
import CVQKD.Fock.CopyTensor

/-! Full coherent copy tensor identification through physical occupation coordinates.
Scalar coordinate series are absolutely summable because their actual Hilbert
series converge; no absolute summability of Hilbert norms is assumed. -/
noncomputable section
open scoped BigOperators ComplexOrder TensorProduct
namespace CVQKD.Fock

theorem unnormalizedCoherent_copy_split (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef) :
    modeRename (splitModes n m) (unnormalizedCoherent (n + m) A) =
      modeUnionTensorIsometry (unnormalizedCoherent n A ⊗ₜ[ℂ] unnormalizedCoherent m A) := by
  apply lp.ext
  funext d
  let d₁ : Occupation (PhysicalModes n) := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  let d₂ : Occupation (PhysicalModes m) := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  have hf := (lp.evalCLM ℂ (fun _ : Occupation (PhysicalModes n) => ℂ) 2 d₁).hasSum
    (hasSum_unnormalizedCoherent n hn A hA)
  have hg := (lp.evalCLM ℂ (fun _ : Occupation (PhysicalModes m) => ℂ) 2 d₂).hasSum
    (hasSum_unnormalizedCoherent m hm A hA)
  change HasSum (fun k => coherentSector n k A d₁) (unnormalizedCoherent n A d₁) at hf
  change HasSum (fun k => coherentSector m k A d₂) (unnormalizedCoherent m A d₂) at hg
  have hp := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq, hg.tsum_eq] at hp
  have hs := (lp.evalCLM ℂ (fun _ : Occupation (PhysicalModes n ⊕ PhysicalModes m) => ℂ) 2 d).hasSum
    ((modeRename (splitModes n m)).toContinuousLinearEquiv.toContinuousLinearMap.hasSum
      (hasSum_unnormalizedCoherent (n + m) (by omega) A hA))
  change HasSum (fun k => modeRename (splitModes n m) (coherentSector (n+m) k A) d)
    (modeRename (splitModes n m) (unnormalizedCoherent (n+m) A) d) at hs
  have hterm (k : ℕ) : modeRename (splitModes n m) (coherentSector (n+m) k A) d =
      ∑ j ∈ Finset.range (k+1), coherentSector n j A d₁ * coherentSector m (k-j) A d₂ := by
    rw [coherentSector_copy_split]
    simp only [lp.coeFn_sum, Finset.sum_apply, modeUnionTensorIsometry_tmul_apply]
    rfl
  simp only [hterm] at hs
  exact hs.unique hp

/-- Determinant prefactors multiply over the number of physical copies. -/
theorem coherentPrefactor_add (n m : ℕ) (A : ParameterMatrix) :
    coherentPrefactor (n+m) A = coherentPrefactor n A * coherentPrefactor m A :=
  pow_add _ n m

/-- The normalized physical copy tensor identity, with an explicit site/bank regrouping. -/
theorem normalizedCoherent_copy_split (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef) :
    modeRename (splitModes n m) (normalizedCoherent (n + m) A) =
      modeUnionTensorIsometry (normalizedCoherent n A ⊗ₜ[ℂ] normalizedCoherent m A) := by
  simp only [normalizedCoherent]
  rw [LinearMapClass.map_smul_of_tower, unnormalizedCoherent_copy_split n m hn hm A hA,
    coherentPrefactor_add]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (coherentPrefactor n A),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (coherentPrefactor m A),
    TensorProduct.smul_tmul_smul, map_smul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  exact_mod_cast (rfl : coherentPrefactor n A * coherentPrefactor m A = _)

/-- Explicit `(r+1)`-fold product of the normalized single-copy vector, regrouped
into the manuscript's actual physical mode banks after every tensor step. -/
def normalizedSingleCopyTensor : (r : ℕ) → ParameterMatrix → Space (PhysicalModes (r+1))
  | 0, A => normalizedCoherent 1 A
  | r+1, A => (modeRename (splitModes (r+1) 1)).symm
      (modeUnionTensorIsometry
        (normalizedSingleCopyTensor r A ⊗ₜ[ℂ] normalizedCoherent 1 A))

/-- The actual coherent vector is the explicitly regrouped finite tensor power
of its single-copy vector. The right-hand side has only the one-copy coherent
vector as its base case. -/
theorem normalizedCoherent_eq_singleCopyTensor (r : ℕ) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    normalizedCoherent (r+1) A = normalizedSingleCopyTensor r A := by
  induction r with
  | zero => rfl
  | succ r ih =>
    apply (modeRename (splitModes (r+1) 1)).injective
    change modeRename (splitModes (r+1) 1) (normalizedCoherent ((r+1)+1) A) =
      modeRename (splitModes (r+1) 1)
        ((modeRename (splitModes (r+1) 1)).symm
          (modeUnionTensorIsometry
            (normalizedSingleCopyTensor r A ⊗ₜ[ℂ] normalizedCoherent 1 A)))
    rw [LinearIsometryEquiv.apply_symm_apply, normalizedCoherent_copy_split (r+1) 1
      (by omega) (by omega) A hA, ih]

end CVQKD.Fock

