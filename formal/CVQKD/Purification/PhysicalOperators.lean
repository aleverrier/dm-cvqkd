import CVQKD.Purification.PhysicalMarginal
import CVQKD.Purification.PhysicalEmbedding

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexConjugate
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.TraceClass CVQKD.Resolution ContinuousLinearMap Matrix

theorem matrixEquiv_vecRankOne {I : Type*} [Fintype I] [DecidableEq I] (C : Matrix I I ℂ) :
    matrixEquiv (vecRankOne C) = rankOneTC (vec C) (vec C) := by
  apply matrixEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change vecRankOne C = Matrix.toEuclideanLin.symm (InnerProductSpace.rankOne ℂ (vec C) (vec C)).toLinearMap
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne]
  rfl

def includePhysicalMatrix (n K : ℕ) (A : Matrix (ABIndex n K × ABIndex n K)
    (ABIndex n K × ABIndex n K) ℂ) : TC (PhysicalSpace n) :=
  crossMap (physicalEmbed n K).toContinuousLinearMap (physicalEmbed n K).toContinuousLinearMap
    (matrixEquiv A)

def physicalCoordinates (n K : ℕ) (T : TC (PhysicalSpace n)) :
    Matrix (ABIndex n K × ABIndex n K) (ABIndex n K × ABIndex n K) ℂ :=
  matrixEquiv.symm (crossMap (physicalEmbed n K).toContinuousLinearMap.adjoint
    (physicalEmbed n K).toContinuousLinearMap.adjoint T)

theorem physicalCoordinates_include (n K : ℕ) (A : Matrix (ABIndex n K × ABIndex n K)
    (ABIndex n K × ABIndex n K) ℂ) : physicalCoordinates n K (includePhysicalMatrix n K A) = A := by
  rw [physicalCoordinates, includePhysicalMatrix, crossMap_comp,
    (physicalEmbed n K).adjoint_comp_self, crossMap_one, LinearEquiv.symm_apply_apply]

/-- The finite rank-one matrix is the exact operator on the physical vector. -/
theorem includePhysicalMatrix_vec (n K : ℕ) (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    includePhysicalMatrix n K (vecRankOne C) =
      rankOneTC (physicalEmbed n K (vec C)) (physicalEmbed n K (vec C)) := by
  rw [includePhysicalMatrix, matrixEquiv_vecRankOne, crossMap_rankOne]
  rfl

theorem physicalEmbed_basis (n K : ℕ) (a b : ABIndex n K) :
    physicalEmbed n K (EuclideanSpace.basisFun (ABIndex n K × ABIndex n K) ℂ (a,b)) =
      occupationKet (pairedOccupation n a.val b.val) := by
  rw [physicalEmbed_eq_sum]
  simp [EuclideanSpace.basisFun_apply, physicalPairKet]

theorem physicalEmbed_adjoint_ket (n K : ℕ) (d e : Occupation (ABModes n)) :
    (physicalEmbed n K).toContinuousLinearMap.adjoint (occupationKet (pairedOccupation n d e)) =
      if hd : d.degree ≤ K then if he : e.degree ≤ K then
        EuclideanSpace.basisFun (ABIndex n K × ABIndex n K) ℂ (⟨d,hd⟩,⟨e,he⟩) else 0 else 0 := by
  apply PiLp.ext
  rintro ⟨a,b⟩
  rw [← EuclideanSpace.basisFun_inner, ← EuclideanSpace.basisFun_inner, adjoint_inner_right]
  change inner ℂ (physicalEmbed n K (EuclideanSpace.basisFun (ABIndex n K × ABIndex n K) ℂ (a,b))) _ = _
  rw [physicalEmbed_basis, occupationKet_inner]
  have hp : pairedOccupation n a.val b.val = pairedOccupation n d e ↔ a.val = d ∧ b.val = e := by
    constructor
    · intro h
      exact Prod.mk.inj (pairedOccupation_injective n h)
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [hp]
  by_cases hd : d.degree ≤ K
  · rw [dif_pos hd]
    by_cases he : e.degree ≤ K
    · rw [dif_pos he, EuclideanSpace.basisFun_inner]
      simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, Prod.mk.injEq]
      congr 1
      exact propext (and_congr
        (show a.val = d ↔ a = ⟨d,hd⟩ from ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
        (show b.val = e ↔ b = ⟨e,he⟩ from ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩))
    · rw [dif_neg he, inner_zero_right, if_neg]
      exact fun h => he (h.2 ▸ b.property)
  · rw [dif_neg hd, inner_zero_right, if_neg]
    exact fun h => hd (h.1 ▸ a.property)

theorem includePhysicalMatrix_coefficient (n K : ℕ)
    (A : Matrix (ABIndex n K × ABIndex n K) (ABIndex n K × ABIndex n K) ℂ)
    (d e f g : Occupation (ABModes n)) :
    inner ℂ (occupationKet (pairedOccupation n d e))
      ((includePhysicalMatrix n K A).val (occupationKet (pairedOccupation n f g))) =
    if hd : d.degree ≤ K then if he : e.degree ≤ K then
      if hf : f.degree ≤ K then if hg : g.degree ≤ K then
        A (⟨d,hd⟩,⟨e,he⟩) (⟨f,hf⟩,⟨g,hg⟩) else 0 else 0 else 0 else 0 := by
  change inner ℂ (occupationKet (pairedOccupation n d e))
    ((physicalEmbed n K).toContinuousLinearMap ((matrixEquiv A).val
      ((physicalEmbed n K).toContinuousLinearMap.adjoint (occupationKet (pairedOccupation n f g))))) = _
  rw [← adjoint_inner_left, physicalEmbed_adjoint_ket, physicalEmbed_adjoint_ket]
  split_ifs
  · simp [matrixEquiv, ofFinite, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  all_goals simp

def physicalTraceCopy (n K : ℕ) (T : TC (PhysicalSpace n)) : TC (Space (ABModes n)) :=
  includeMatrix K (physicalCoordinates n K T).traceRight

def physicalTraceAB (n K : ℕ) (T : TC (PhysicalSpace n)) : TC (Space (ABModes n)) :=
  includeMatrix K (physicalCoordinates n K T).traceLeft

theorem tsum_cutoff {M : Type*} [Fintype M] [DecidableEq M] (K : ℕ) (g : Occupation M → ℂ)
    (hg : ∀ d, ¬d.degree ≤ K → g d = 0) : ∑' d, g d = ∑ a : CutoffIndex M K, g a.val := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  symm
  apply tsum_subtype_eq_of_support_subset
  intro d hd
  by_contra hn
  exact hd (hg d hn)

/-- Full physical occupation-basis partial trace, including every copy mode
and all off-cutoff AB entries; this is not only a finite matrix alias. -/
theorem physicalTraceCopy_coefficient (n K : ℕ)
    (A : Matrix (ABIndex n K × ABIndex n K) (ABIndex n K × ABIndex n K) ℂ)
    (d f : Occupation (ABModes n)) :
    inner ℂ (occupationKet d) ((physicalTraceCopy n K (includePhysicalMatrix n K A)).val (occupationKet f)) =
      ∑' e : Occupation (ABModes n), inner ℂ (occupationKet (pairedOccupation n d e))
        ((includePhysicalMatrix n K A).val (occupationKet (pairedOccupation n f e))) := by
  rw [physicalTraceCopy, physicalCoordinates_include, includeMatrix_coefficient]
  rw [tsum_cutoff K _ (fun e he => by rw [includePhysicalMatrix_coefficient]; split_ifs <;> simp_all)]
  simp only [includePhysicalMatrix_coefficient]
  have ha : ∀ a : ABIndex n K, a.val.degree ≤ K := fun a => a.property
  by_cases hd : d.degree ≤ K <;> by_cases hf : f.degree ≤ K
  all_goals simp [hd, hf, ha, Matrix.traceRight]

theorem physicalTraceAB_coefficient (n K : ℕ)
    (A : Matrix (ABIndex n K × ABIndex n K) (ABIndex n K × ABIndex n K) ℂ)
    (e g : Occupation (ABModes n)) :
    inner ℂ (occupationKet e) ((physicalTraceAB n K (includePhysicalMatrix n K A)).val (occupationKet g)) =
      ∑' d : Occupation (ABModes n), inner ℂ (occupationKet (pairedOccupation n d e))
        ((includePhysicalMatrix n K A).val (occupationKet (pairedOccupation n d g))) := by
  rw [physicalTraceAB, physicalCoordinates_include, includeMatrix_coefficient]
  rw [tsum_cutoff K _ (fun d hd => by rw [includePhysicalMatrix_coefficient]; split_ifs; simp_all)]
  simp only [includePhysicalMatrix_coefficient]
  have ha : ∀ a : ABIndex n K, a.val.degree ≤ K := fun a => a.property
  by_cases he : e.degree ≤ K <;> by_cases hg : g.degree ≤ K
  all_goals simp [he, hg, ha, Matrix.traceLeft]

end CVQKD.Purification
