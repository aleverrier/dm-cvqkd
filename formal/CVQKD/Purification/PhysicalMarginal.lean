import CVQKD.Purification.EveCutoff
import CVQKD.TraceClass.MatrixInterface
import CVQKD.TraceClass.MarginalPositive
import CVQKD.Purification.CutoffAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexConjugate
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.TraceClass ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def occupationBlock (rho : TC (EveSpace (Occupation M) E)) (d f : Occupation M) : TC E :=
  crossMap (lp.evalCLM ℂ (fun _ : Occupation M => E) 2 d)
    (lp.evalCLM ℂ (fun _ : Occupation M => E) 2 f) rho

omit [CompleteSpace E] in
theorem eval_include (K : ℕ) (d : Occupation M) :
    lp.evalCLM ℂ (fun _ : Occupation M => E) 2 d ∘L
      (eveCutoffInclude K).toContinuousLinearMap =
    if h : d.degree ≤ K then coord ⟨d,h⟩ else 0 := by
  ext x
  change eveCutoffInclude K x d = _
  rw [eveCutoffInclude_apply]
  split_ifs <;> rfl

theorem occupationBlock_include (K : ℕ) (rho : TC (Blocks (CutoffIndex M K) E)) (d f : Occupation M) :
    occupationBlock (includeEve K rho) d f =
    if hd : d.degree ≤ K then if hf : f.degree ≤ K then block rho ⟨d,hd⟩ ⟨f,hf⟩ else 0 else 0 := by
  rw [occupationBlock, includeEve, crossMap_comp, eval_include, eval_include]
  split_ifs
  · rfl
  all_goals apply Subtype.ext; simp [crossMap_val]

def includeMatrix (K : ℕ) (A : Matrix (CutoffIndex M K) (CutoffIndex M K) ℂ) : TC (Space M) :=
  crossMap (cutoffInclude M K).toContinuousLinearMap (cutoffInclude M K).toContinuousLinearMap
    (matrixEquiv A)

theorem cutoff_adjoint_ket (K : ℕ) (d : Occupation M) :
    (cutoffInclude M K).toContinuousLinearMap.adjoint (occupationKet d) =
      if h : d.degree ≤ K then EuclideanSpace.basisFun (CutoffIndex M K) ℂ ⟨d,h⟩ else 0 := by
  apply PiLp.ext
  intro a
  rw [← EuclideanSpace.basisFun_inner, ← EuclideanSpace.basisFun_inner]
  rw [adjoint_inner_right]
  change inner ℂ (cutoffInclude M K (EuclideanSpace.basisFun (CutoffIndex M K) ℂ a))
    (occupationKet d) = _
  rw [cutoffInclude_basis, occupationKet_inner]
  by_cases hd : d.degree ≤ K
  · rw [dif_pos hd, EuclideanSpace.basisFun_inner]
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    congr 1
    exact propext (show a.val = d ↔ a = ⟨d,hd⟩ from
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  · rw [dif_neg hd, inner_zero_right, if_neg]
    exact fun h => hd (h ▸ a.property)

theorem includeMatrix_coefficient (K : ℕ)
    (A : Matrix (CutoffIndex M K) (CutoffIndex M K) ℂ) (d f : Occupation M) :
    inner ℂ (occupationKet d) ((includeMatrix K A).val (occupationKet f)) =
    if hd : d.degree ≤ K then if hf : f.degree ≤ K then A ⟨d,hd⟩ ⟨f,hf⟩ else 0 else 0 := by
  change inner ℂ (occupationKet d) ((cutoffInclude M K).toContinuousLinearMap
    ((matrixEquiv A).val ((cutoffInclude M K).toContinuousLinearMap.adjoint (occupationKet f)))) = _
  rw [← adjoint_inner_left, cutoff_adjoint_ket, cutoff_adjoint_ket]
  split_ifs
  · simp [matrixEquiv, ofFinite, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  all_goals simp

/-- Physical AB partial trace on the requested supported inputs. Its full
occupation-basis characterization below includes all off-cutoff entries. -/
def supportedMarginal (K : ℕ) (rho : TC (EveSpace (Occupation M) E)) : TC (Space M) :=
  includeMatrix K (marginal (compressEve K rho))

theorem supportedMarginal_coefficient (K : ℕ) (rho : TC (EveSpace (Occupation M) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) (d f : Occupation M) :
    inner ℂ (occupationKet d) ((supportedMarginal K rho).val (occupationKet f)) =
      trace (occupationBlock rho d f) := by
  rw [supportedMarginal, includeMatrix_coefficient]
  conv_rhs => rw [← includeEve_compress K rho hs]
  rw [occupationBlock_include]
  split_ifs <;> simp [marginal_apply]

theorem supportedMarginal_trace (K : ℕ) (rho : TC (EveSpace (Occupation M) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    trace (supportedMarginal K rho) = trace rho := by
  rw [supportedMarginal, includeMatrix, trace_isometry, matrixEquiv_trace,
    marginal_trace, compressEve_trace K rho hs]

theorem supportedMarginal_positive (K : ℕ) (rho : TC (EveSpace (Occupation M) E))
    (hr : rho.val.IsPositive) : (supportedMarginal K rho).val.IsPositive := by
  have hc : (compressEve K rho).val.IsPositive := by
    change ((eveCutoffCoordinates (M := M) (E := E) K) ∘L rho.val ∘L (eveCutoffCoordinates (M := M) (E := E) K).adjoint).IsPositive
    exact hr.conj_adjoint (eveCutoffCoordinates (M := M) (E := E) K)
  have hm := marginal_positive (compressEve K rho) hc
  have hA := (matrixEquiv_positive (marginal (compressEve K rho))).mpr hm
  change ((cutoffInclude M K).toContinuousLinearMap ∘L
    (matrixEquiv (marginal (compressEve K rho))).val ∘L
      (cutoffInclude M K).toContinuousLinearMap.adjoint).IsPositive
  exact hA.conj_adjoint (cutoffInclude M K).toContinuousLinearMap

end CVQKD.Purification
