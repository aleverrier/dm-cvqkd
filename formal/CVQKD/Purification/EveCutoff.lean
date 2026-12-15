import CVQKD.Purification.EveTensor
import CVQKD.Purification.OccupationCutoff
import CVQKD.TraceClass.Blocks
import CVQKD.TraceClass.Isometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.TraceClass ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def eveCutoffLinear (K : ℕ) : Blocks (CutoffIndex M K) E →ₗ[ℂ] EveSpace (Occupation M) E where
  toFun x := ∑ a, lp.single 2 a.val (x a)
  map_add' x y := by simp [lp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [lp.single_smul, Finset.smul_sum]

omit [CompleteSpace E] in
theorem eveCutoffLinear_apply (K : ℕ) (x : Blocks (CutoffIndex M K) E) (d : Occupation M) :
    eveCutoffLinear K x d = if h : d.degree ≤ K then x ⟨d,h⟩ else 0 := by
  simp only [eveCutoffLinear, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_sum,
    Finset.sum_apply, lp.single_apply, Pi.single_apply]
  split_ifs with hd
  · rw [Finset.sum_eq_single (⟨d,hd⟩ : CutoffIndex M K)]
    · simp
    · intro a _ ha
      have hne : a.val ≠ d := fun h => ha (Subtype.ext h)
      simp [Ne.symm hne]
    · simp
  · apply Finset.sum_eq_zero
    intro a _
    have hne : a.val ≠ d := fun h => hd (h ▸ a.property)
    simp [Ne.symm hne]

omit [CompleteSpace E] in
theorem eveCutoffLinear_inner (K : ℕ) (x y : Blocks (CutoffIndex M K) E) :
    inner ℂ (eveCutoffLinear K x) (eveCutoffLinear K y) = inner ℂ x y := by
  change inner ℂ (∑ a, lp.single 2 a.val (x a)) (eveCutoffLinear K y) = _
  simp only [sum_inner, lp.inner_single_left, eveCutoffLinear_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [dif_pos a.property]

def eveCutoffInclude (K : ℕ) : Blocks (CutoffIndex M K) E →ₗᵢ[ℂ] EveSpace (Occupation M) E :=
  (eveCutoffLinear K).isometryOfInner (eveCutoffLinear_inner K)

omit [CompleteSpace E] in
theorem eveCutoffInclude_apply (K : ℕ) (x : Blocks (CutoffIndex M K) E) (d : Occupation M) :
    eveCutoffInclude K x d = if h : d.degree ≤ K then x ⟨d,h⟩ else 0 :=
  eveCutoffLinear_apply K x d

def eveCutoffCoordinates (K : ℕ) : EveSpace (Occupation M) E →L[ℂ] Blocks (CutoffIndex M K) E :=
  (eveCutoffInclude K).toContinuousLinearMap.adjoint

theorem eveCutoffCoordinates_apply (K : ℕ) (x : EveSpace (Occupation M) E) (a : CutoffIndex M K) :
    eveCutoffCoordinates K x a = x a.val := by
  apply ext_inner_left ℂ
  intro e
  have hinner := (insert_inner (F := E) a e (eveCutoffCoordinates K x)).symm
  rw [hinner]
  change inner ℂ (TraceClass.insert a e) ((eveCutoffInclude (M := M) (E := E) K).toContinuousLinearMap.adjoint x) = _
  rw [adjoint_inner_right]
  have hi : eveCutoffInclude K (TraceClass.insert a e) = lp.single 2 a.val e := by
    apply lp.ext
    funext d
    rw [eveCutoffInclude_apply, lp.single_apply, Pi.single_apply]
    by_cases he : d = a.val
    · subst d
      rw [dif_pos a.property]
      simp [insert_apply]
    · by_cases hd : d.degree ≤ K
      · rw [dif_pos hd]
        have hn : (⟨d,hd⟩ : CutoffIndex M K) ≠ a := fun h => he (congrArg Subtype.val h)
        simp [insert_apply, hn, he]
      · simp [hd, he]
  change inner ℂ (eveCutoffInclude K (TraceClass.insert a e)) x = _
  rw [hi, lp.inner_single_left]

def evePhotonCutoff (K : ℕ) : EveSpace (Occupation M) E →L[ℂ] EveSpace (Occupation M) E :=
  (eveCutoffInclude K).toContinuousLinearMap ∘L eveCutoffCoordinates K

theorem evePhotonCutoff_apply (K : ℕ) (x : EveSpace (Occupation M) E) (d : Occupation M) :
    evePhotonCutoff K x d = if d.degree ≤ K then x d else 0 := by
  change eveCutoffInclude K (eveCutoffCoordinates K x) d = _
  rw [eveCutoffInclude_apply]
  simp only [eveCutoffCoordinates_apply]
  split_ifs <;> rfl

/-- This is the actual photon projector tensor the identity on E. -/
theorem evePhotonCutoff_product (K : ℕ) (x : Space M) (e : E) :
    evePhotonCutoff K (eveProduct x e) = eveProduct (photonCutoff M K x) e := by
  apply lp.ext
  funext d
  simp only [evePhotonCutoff_apply, eveProduct_apply, photonCutoff,
    occupationProjection_apply]
  split_ifs <;> simp

def compressEve (K : ℕ) : TC (EveSpace (Occupation M) E) →ₗ[ℂ] TC (Blocks (CutoffIndex M K) E) :=
  crossMap (eveCutoffCoordinates K) (eveCutoffCoordinates K)

def includeEve (K : ℕ) : TC (Blocks (CutoffIndex M K) E) →ₗ[ℂ] TC (EveSpace (Occupation M) E) :=
  crossMap (eveCutoffInclude K).toContinuousLinearMap (eveCutoffInclude K).toContinuousLinearMap

theorem includeEve_compress (K : ℕ) (rho : TC (EveSpace (Occupation M) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) : includeEve K (compressEve K rho) = rho := by
  rw [includeEve, compressEve, crossMap_comp]
  exact Subtype.ext hs

theorem compressEve_include (K : ℕ) (rho : TC (Blocks (CutoffIndex M K) E)) :
    compressEve K (includeEve K rho) = rho := by
  rw [includeEve, compressEve, crossMap_comp, eveCutoffCoordinates,
    (eveCutoffInclude (M := M) (E := E) K).adjoint_comp_self, crossMap_one]

theorem includeEve_trace (K : ℕ) (rho : TC (Blocks (CutoffIndex M K) E)) :
    trace (includeEve K rho) = trace rho := trace_isometry _ _

theorem compressEve_trace (K : ℕ) (rho : TC (EveSpace (Occupation M) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) : trace (compressEve K rho) = trace rho := by
  rw [← includeEve_trace K, includeEve_compress K rho hs]

end CVQKD.Purification
