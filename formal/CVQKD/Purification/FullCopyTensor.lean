import CVQKD.Purification.SeparableTensor
import CVQKD.Purification.PhysicalEmbedding
import CVQKD.TraceClass.TraceNormMap

/-! Full, untruncated identification of the four-species physical Fock
space with AB tensor its canonical copy. This interface preserves every
occupation coefficient and is distinct from the earlier two-cutoff wrapper. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexConjugate
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution CVQKD.TraceClass
variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem eveBasisFamily_orthonormal (b : HilbertBasis κ ℂ E) :
    Orthonormal ℂ (fun q : ι × κ => lp.single (E := fun _ : ι => E) 2 q.1 (b q.2)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [lp.inner_single_left]
  simp only [lp.single_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, Prod.mk.injEq, true_and]
    exact orthonormal_iff_ite.mp b.orthonormal k l
  · simp [hij]

omit [CompleteSpace E] in
theorem eveBasisFamily_orthogonal_eq_bot (b : HilbertBasis κ ℂ E) :
    (Submodule.span ℂ (Set.range (fun q : ι × κ =>
      lp.single (E := fun _ : ι => E) 2 q.1 (b q.2))))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  apply lp.ext
  funext i
  apply b.repr.injective
  ext k
  simp only [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, inner_zero_right]
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (show lp.single (E := fun _ : ι => E) 2 i (b k) ∈
      Set.range (fun q : ι × κ => lp.single (E := fun _ : ι => E) 2 q.1 (b q.2))
        from ⟨(i,k), rfl⟩)) hv
  simpa only [lp.inner_single_left] using h

def eveBasis (b : HilbertBasis κ ℂ E) : HilbertBasis (ι × κ) ℂ (EveSpace ι E) :=
  HilbertBasis.mkOfOrthogonalEqBot (eveBasisFamily_orthonormal b) (eveBasisFamily_orthogonal_eq_bot b)

@[simp] theorem eveBasis_apply (b : HilbertBasis κ ℂ E) (q : ι × κ) :
    eveBasis b q = lp.single (E := fun _ : ι => E) 2 q.1 (b q.2) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) q

@[simp] theorem eveBasis_repr (b : HilbertBasis κ ℂ E) (v : EveSpace ι E) (i : ι) (k : κ) :
    (eveBasis b).repr v (i,k) = inner ℂ (b k) (v i) := by
  rw [HilbertBasis.repr_apply_apply, eveBasis_apply, lp.inner_single_left]

def pairedOccupationEquiv (n : ℕ) :
    Occupation (ABModes n) × Occupation (ABModes n) ≃ Occupation (PhysicalModes n) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans
    (Finsupp.equivCongrLeft (regroupABCopy n).symm)

@[simp] theorem pairedOccupationEquiv_apply (n : ℕ) (d e : Occupation (ABModes n)) :
    pairedOccupationEquiv n (d,e) = pairedOccupation n d e := rfl

/-- A genuine isometric equivalence on the entire physical Fock space. -/
def physicalEveEquiv (n : ℕ) : PhysicalSpace n ≃ₗᵢ[ℂ]
    EveSpace (Occupation (ABModes n)) (Space (ABModes n)) :=
  (occupationReindex (pairedOccupationEquiv n)).trans
    (eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr.symm

@[simp] theorem physicalEveEquiv_apply (n : ℕ) (v : PhysicalSpace n)
    (d e : Occupation (ABModes n)) :
    physicalEveEquiv n v d e = v (pairedOccupation n d e) := by
  have h := congrArg (fun w : lp (fun _ : Occupation (ABModes n) ×
      Occupation (ABModes n) => ℂ) 2 => w (d,e))
    ((eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr.apply_symm_apply
      (occupationReindex (pairedOccupationEquiv n) v))
  simp only [eveBasis_repr, occupationReindex_apply, pairedOccupationEquiv_apply] at h
  change inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e)
      (physicalEveEquiv n v d) = v (pairedOccupation n d e) at h
  have he : inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e)
      (physicalEveEquiv n v d) = physicalEveEquiv n v d e := by
    exact (occupationBasis (ι := Occupation (ABModes n))).repr_apply_apply _ _ |>.symm
  exact he.symm.trans h

theorem physicalEveEquiv_ket (n : ℕ) (d e : Occupation (ABModes n)) :
    physicalEveEquiv n (occupationKet (pairedOccupation n d e)) =
      eveProduct (occupationKet d) (occupationKet e) := by
  apply lp.ext
  funext a
  apply lp.ext
  funext b
  simp only [physicalEveEquiv_apply, occupationKet_apply, eveProduct_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have h : pairedOccupation n a b = pairedOccupation n d e ↔ a = d ∧ b = e := by
    rw [← Prod.mk.injEq]
    exact (pairedOccupationEquiv n).injective.eq_iff (a := (a,b)) (b := (d,e))
  simp only [h]
  split_ifs <;> simp_all

def physicalToEve (n : ℕ) : HermitianTC (PhysicalSpace n) →L[ℝ]
    HermitianTC (EveSpace (Occupation (ABModes n)) (Space (ABModes n))) :=
  HermitianTC.sandwichCLM (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap

theorem physicalToEve_positive (n : ℕ) {T : HermitianTC (PhysicalSpace n)}
    (hT : HermitianTC.Positive T) : HermitianTC.Positive (physicalToEve n T) :=
  HermitianTC.sandwichMap_positive _ hT

theorem physicalToEve_norm (n : ℕ) (T : HermitianTC (PhysicalSpace n)) :
    ‖physicalToEve n T‖ = ‖T‖ :=
  HermitianTC.sandwichMap_isometry_norm (physicalEveEquiv n).toLinearIsometry T

end CVQKD.Purification
