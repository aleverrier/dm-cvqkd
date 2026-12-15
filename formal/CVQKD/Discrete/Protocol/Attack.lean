import CVQKD.Discrete.Protocol.Block

/-! Finite ancilla amplification of the actual attack, including off-diagonal entries. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels
  CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}


variable {I H G : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def selectRow (a : I → ℂ) : Blocks I H →L[ℂ] H :=
  ∑ i, a i • coord i

omit [CompleteSpace H] in
theorem selectRow_apply (a : I → ℂ) (v : Blocks I H) :
    selectRow a v = ∑ i, a i • v i := by
  simp only [selectRow, _root_.sum_apply, smul_apply, coord_apply]

theorem selectRow_cross (a b : I → ℂ) (T : TC (Blocks I H)) :
    crossMap (selectRow a) (selectRow b) T =
      ∑ i, ∑ j, (a i * conj (b j)) • block T i j := by
  apply Subtype.ext
  ext x : 1
  simp only [crossMap_val, selectRow, map_sum, map_smulₛₗ, comp_apply,
    _root_.sum_apply, smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    RingHom.id_apply, Finset.smul_sum, ← smul_assoc, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  rfl

theorem selectRow_channel (N : SchrodingerCPTP H G) (a b : I → ℂ) (v : Blocks I H) :
    crossMap (selectRow a) (selectRow b) (finiteAmplification N.map I (rankOneTC v v)) =
      N.map (rankOneTC (selectRow a v) (selectRow b v)) := by
  rw [← crossMap_rankOne, selectRow_cross, selectRow_cross]
  simp only [map_sum, map_smul, finiteAmplification_block]

def placeNumbers (n m : ℕ) :
    Blocks (Words n m) H →L[ℂ] EveSpace (Occupation (Fin n)) H :=
  ∑ k, (eveKet (numberProduct k)).comp (coord k)

omit [CompleteSpace H] in
theorem placeNumbers_apply (v : Blocks (Words n m) H) :
    placeNumbers n m v = ∑ k, eveProduct (numberProduct k) (v k) := by
  simp only [placeNumbers, _root_.sum_apply, comp_apply, coord_apply, eveKet_apply]

omit [CompleteSpace H] in
theorem placeNumbers_inner (u v : Blocks (Words n m) H) :
    inner ℂ (placeNumbers n m u) (placeNumbers n m v) = inner ℂ u v := by
  rw [placeNumbers_apply, placeNumbers_apply, sum_inner, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  simp [eveProduct_inner, numberProduct_inner, ite_mul]

def placeIsometry (n m : ℕ) :
    Blocks (Words n m) H →ₗᵢ[ℂ] EveSpace (Occupation (Fin n)) H where
  toLinearMap := (placeNumbers n m).toLinearMap
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re (placeNumbers_inner v v)

theorem bra_place (m : ℕ) (x : Space (Fin n)) :
    (eveBra (E := H) x).comp (placeIsometry n m).toContinuousLinearMap =
      selectRow (fun k : Words n m => inner ℂ x (numberProduct k)) := by
  apply ContinuousLinearMap.ext
  intro v
  change eveBra x (placeNumbers n m v) = _
  rw [placeNumbers_apply, selectRow_apply, map_sum]
  simp only [eveBra_product]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def attackEmbed (n m : ℕ) :
    Blocks (Words n m) (EveSpace (Occupation (Fin n)) E) →ₗᵢ[ℂ] Joint n E :=
  (abEveSplit n).symm.toLinearIsometry.comp (placeIsometry n m)

variable (C : Constellation m) (K : Mixing m) (N : BlockChannel n E)

def attacked : TC (Joint n E) :=
  let A := (attackEmbed (E := E) n m).toContinuousLinearMap
  let v := sourceBlock C K n
  crossMap A A (finiteAmplification N.map (Words n m) (rankOneTC v v))

theorem attacked_positive : (attacked C K N).val.IsPositive :=
  TraceClass.sandwich_positive _ (N.completely_positive _ _ (isPositive_rankOne_self _))

theorem attacked_trace : trace (attacked C K N) = 1 := by
  unfold attacked
  dsimp only
  rw [trace_isometry, N.finiteAmplification_trace, trace_rankOneTC, inner_self_eq_norm_sq_to_K]
  change (‖sourceBlock C K n‖ : ℂ) ^ 2 = 1
  rw [← Complex.ofReal_pow, sourceBlock_normalized, Complex.ofReal_one]

theorem sample_product (L : Levels m →L[ℂ] Levels m) (r : Words n m) (y : Outcome n)
    (e : E) :
    abEveSplit n (eveProduct (recordSample L r y) e) =
      eveProduct (aliceSample L r) (eveProduct (opticalCoherent (conjugateRecord n y)) e) := by
  ext i j
  rw [abEveSplit_apply, eveProduct_apply, eveProduct_apply]
  change recordSample L r y (finiteCopyOccupationPair n (i,j)) • e = _
  rw [recordSample, packRows_apply, mul_smul]
  simp only [lp.coeFn_smul, Pi.smul_apply, eveProduct_apply, opticalCoherent_apply]
  rfl

theorem sample_bra (L : Levels m →L[ℂ] Levels m) (r : Words n m) (y : Outcome n) :
    (eveBra (E := E) (recordSample L r y)).comp (attackEmbed n m).toContinuousLinearMap =
      (eveBra (opticalCoherent (conjugateRecord n y))).comp
        (selectRow (fun k : Words n m => inner ℂ (aliceSample L r) (numberProduct k))) := by
  rw [← bra_place]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro e
  simp only [comp_apply, eveBra, adjoint_inner_right, eveKet_apply, ← sample_product]
  change inner ℂ (eveProduct (recordSample L r y) e)
    ((abEveSplit n).symm (placeNumbers n m v)) =
    inner ℂ (abEveSplit n (eveProduct (recordSample L r y) e)) (placeNumbers n m v)
  rw [← (abEveSplit (E := E) n).symm.inner_map_map, (abEveSplit n).symm_apply_apply]

theorem sample_state_preparation (r : Words n m) (y : Outcome n) :
    sampleState (samplingMap C K) (attacked C K N) r y =
      (wordProb C r : ℂ) • TraceClass.HermitianTC.toTC (preparedDensity n N (sent C r) y) := by
  unfold sampleState attacked
  dsimp only
  rw [crossMap_comp, sample_bra, ← crossMap_comp, selectRow_channel, selectRow_apply,
    exact_block_preparation, rankOneTC_smul, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← sq, Real.sq_sqrt (wordProb_nonneg C r), map_smul, map_smul]
  rfl

end CVQKD.Discrete
