import CVQKD.Discrete.Recovery.TensorScore
import CVQKD.Components.FiniteCopyOptical

/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {n m : ℕ}

def aliceTuple (n : ℕ) : TupleSpace n →L[ℂ] Space (Fin n) :=
  (occupationReindex (outcomeOccupationCopies n)).toLinearIsometry.toContinuousLinearMap

theorem aliceTuple_coherent (x : Outcome n) :
    aliceTuple n (tupleCoherent (WithLp.ofLp x)) = opticalCoherent x := by
  apply lp.ext
  funext k
  rw [opticalCoherent_apply, opticalCoeff_record_product]
  change finiteOccupationProduct n (fun i => oneModeCoherent (x i))
    (outcomeOccupationCopies n k) = _
  rw [finiteOccupationProduct_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact opticalCoherent_apply (recordCopy n x i) _

def packRows (y : Outcome n) : TupleSpace n →L[ℂ] Space (ABModes n) :=
  (occupationReindex (finiteCopyOccupationPair n).symm).toLinearIsometry.toContinuousLinearMap.comp
    ((joinKet.flip (opticalCoherent (conjugateFiniteCopyOutcome n y))).comp (aliceTuple n))

def recordSample (L : Levels m →L[ℂ] Levels m) (r : Fin n → Fin m) (y : Outcome n) :
    Space (ABModes n) := packRows y (tupleSample L r)

theorem packRows_apply (y : Outcome n) (u : TupleSpace n) (i j : Occupation (Fin n)) :
    packRows y u (finiteCopyOccupationPair n (i,j)) =
      aliceTuple n u i * opticalCoeff (conjugateFiniteCopyOutcome n y) j := by
  change occupationProduct (aliceTuple n u) (opticalCoherent (conjugateFiniteCopyOutcome n y))
    ((finiteCopyOccupationPair n).symm (finiteCopyOccupationPair n (i,j))) = _
  rw [Equiv.symm_apply_apply, occupationProduct_apply, opticalCoherent_apply]

theorem recordSample_coeff (L : Levels m →L[ℂ] Levels m) (r : Fin n → Fin m) (y : Outcome n)
    (i j : Occupation (Fin n)) :
    recordSample L r y (finiteCopyOccupationPair n (i,j)) =
      (∏ k, sampleKet L (r k) (outcomeOccupationCopies n i k)) *
        opticalCoeff (conjugateFiniteCopyOutcome n y) j := by
  rw [recordSample, packRows_apply]
  rfl

theorem packRows_coherent (y x : Outcome n) :
    packRows y (tupleCoherent (WithLp.ofLp x)) = opticalCoherent (recordAmplitude n x y) := by
  apply lp.ext
  funext k
  obtain ⟨⟨i,j⟩, rfl⟩ := (finiteCopyOccupationPair n).surjective k
  rw [packRows_apply, aliceTuple_coherent, opticalCoherent_apply, opticalCoherent_apply,
    recordAmplitude_eq_pack, opticalCoeff_packFiniteCopyAB]

theorem continuous_recordSample (L : Levels m →L[ℂ] Levels m) (r : Fin n → Fin m) :
    Continuous (recordSample L r) := by
  have hc : Continuous (conjugateFiniteCopyOutcome n) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i =>
      (PiLp.continuous_apply 2 _ i).star))
  exact (occupationReindex (finiteCopyOccupationPair n).symm).continuous.comp
    ((joinKet (aliceTuple n (tupleSample L r))).continuous.comp
      (continuous_opticalCoherent.comp hc))

/-- The factor 1/π per Alice outcome is in fieldPrice. The remaining n
factors of 1/π for Bob are inserted at the outer integration. -/
theorem fieldPrice_formula (s h a : ℝ) (x y : Outcome n) :
    fieldPrice s h a (WithLp.ofLp y) (WithLp.ofLp x) =
      piWeight ^ n * ENNReal.ofReal (Real.exp (-s *
        (h * ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * a * (inner ℂ x y).re))) := by
  unfold fieldPrice scoreWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    ← Finset.mul_sum]
  have he (i : Fin n) : inner ℂ (x i) (y i) = conj (x i) * y i := by
    rw [RCLike.inner_apply, mul_comm]
  simp only [opticalScore, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, he, Complex.re_sum]

theorem fieldPrice_invariant (s h a : ℝ) (U : ModeUnitary n) (x y : Outcome n) :
    fieldPrice s h a (WithLp.ofLp (outcomeAction n U y)) (WithLp.ofLp (outcomeAction n U x)) =
    fieldPrice s h a (WithLp.ofLp y) (WithLp.ofLp x) := by
  rw [fieldPrice_formula, fieldPrice_formula, (outcomeAction n U).norm_map,
    (outcomeAction n U).norm_map, (outcomeAction n U).inner_map_map]

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem joint_tensor_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Fin n → ℂ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i)
    (ψ : EveSpace (Occupation (ABModes n)) H) (R : H →L[ℂ] G)
    (A : TupleSpace n →L[ℂ] Space (ABModes n)) :
    ∑ r, samplePrice s h a q y r * mass (R (eveBra (A (tupleSample L r)) ψ)) ≤
      (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x, fieldPrice s h a y x *
        mass (R (eveBra (A (tupleCoherent x)) ψ)) := by
  apply lift_mass
  · intro e
    simp only [← adjoint_inner_left R, inner_eveBra, ← adjoint_inner_right A]
    exact measurable_tuple_field _ _ _ _ _
  · intro e
    simp only [← adjoint_inner_left R, inner_eveBra, ← adjoint_inner_right A]
    exact tensor_score_scalar hs hh a q L y c hc hL _

def recordVector (ψ : EveSpace (Occupation (ABModes n)) H) (z : Outcome n × Outcome n) : H :=
  eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) ψ

theorem continuous_recordVector (ψ : EveSpace (Occupation (ABModes n)) H) :
    Continuous (recordVector ψ) :=
  (continuous_opticalBra_apply ψ).comp (continuous_recordAmplitude n)

/-- The rotated continuous field is the output of the actual simultaneous
action. The discrete samples and disk charges remain at the unrotated y. -/
theorem rotated_tensor_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Outcome n)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i)
    (ψ : EveSpace (Occupation (ABModes n)) H) (R : H →L[ℂ] G) (U : ModeUnitary n) :
    ∑ r, samplePrice s h a q (WithLp.ofLp y) r *
      mass (R (eveBra (abAction n U (recordSample L r y)) ψ)) ≤
      (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x : Outcome n, fieldPrice s h a (WithLp.ofLp y)
        (WithLp.ofLp x) * mass (R (recordVector ψ (recordAction n U (x,y)))) := by
  let A := (abAction n U).toLinearIsometry.toContinuousLinearMap.comp (packRows y)
  refine (joint_tensor_score hs hh a q L (WithLp.ofLp y) c hc hL ψ R A).trans_eq ?_
  congr 1
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm
  have hm : MeasurePreserving e volume volume := complex_volume_preserving_ofLp (Fin n)
  have hchange (f : (Fin n → ℂ) → ℝ≥0∞) : (∫⁻ x, f x) = ∫⁻ x, f (e x) := by
    rw [← hm.map_eq, e.measurableEmbedding.lintegral_map]
  rw [hchange]
  apply lintegral_congr
  intro x
  change fieldPrice s h a (WithLp.ofLp y) (WithLp.ofLp x) *
    mass (R (eveBra (abAction n U (packRows y (tupleCoherent (WithLp.ofLp x)))) ψ)) = _
  rw [packRows_coherent, abAction_opticalCoherent]
  rfl

end CVQKD.Discrete
