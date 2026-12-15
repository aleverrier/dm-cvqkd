import CVQKD.Heterodyne.RetainedResolution
import CVQKD.Purification.FullCopyTensor
import CVQKD.TraceClass.PositiveSeries
import CVQKD.VirtualSymmetry.CanonicalComparisonBase

/-! Full countable pure-state marginals and their exact optical resolution.
All occupation indices are retained. The marginal is constructed by the
existing positive density integral in ambient bounded operators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
  ContinuousLinearMap InnerProductSpace
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

local instance occupationMeasurableSpace : MeasurableSpace (Occupation M) := ⊤

omit [DecidableEq M] [SeparableSpace E] in
theorem pureColumns_integrable (ψ : EveSpace (Occupation M) E) :
    Integrable (fun d => rankOneHermitian (ψ d)) Measure.count := by
  apply integrable_count_iff.mpr
  simpa only [rankOneHermitian_norm] using
    (show Summable (fun d => ‖ψ d‖ ^ 2) by
      simpa using (lp.memℓp ψ).summable (by norm_num))

/-- The entire Eve marginal of the original completed pure vector. -/
def pureEveMarginal (ψ : EveSpace (Occupation M) E) : HermitianTC E :=
  densityIntegral (fun d => rankOneHermitian (ψ d)) Measure.count

omit [DecidableEq M] in
theorem pureEveMarginal_positive (ψ : EveSpace (Occupation M) E) :
    Positive (pureEveMarginal ψ) :=
  densityIntegral_positive (pureColumns_integrable ψ)
    (Eventually.of_forall fun _ => rankOneHermitian_positive _)

omit [DecidableEq M] in
theorem pureEveMarginal_hasSum (ψ : EveSpace (Occupation M) E) :
    HasSum (fun d => rankOneHermitian (ψ d)) (pureEveMarginal ψ) :=
  densityIntegral_count_hasSum (pureColumns_integrable ψ) (fun _ => rankOneHermitian_positive _)

omit [DecidableEq M] in
theorem pureEveMarginal_trace (ψ : EveSpace (Occupation M) E) :
    realTrace (pureEveMarginal ψ) = ‖ψ‖ ^ 2 := by
  rw [pureEveMarginal, densityIntegral_trace (pureColumns_integrable ψ)
    (Eventually.of_forall fun _ => rankOneHermitian_positive _)]
  simp only [rankOneHermitian_trace]
  have hi : Integrable (fun d => ‖ψ d‖ ^ 2) Measure.count := by
    simpa only [rankOneHermitian_norm] using (pureColumns_integrable ψ).norm
  rw [integral_countable hi]
  simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ).symm

omit [DecidableEq M] in
theorem pureEveMarginal_inner (ψ : EveSpace (Occupation M) E) (u v : E) :
    inner ℂ u (operator (pureEveMarginal ψ) v) =
      inner ℂ (eveCoordinate v ψ) (eveCoordinate u ψ) := by
  have hi := pureColumns_integrable ψ
  rw [pureEveMarginal, densityIntegral_operator hi
    (Eventually.of_forall fun _ => rankOneHermitian_positive _), ambientIntegral_inner hi]
  have hs := (((ContinuousLinearMap.apply ℂ E v).integrable_comp (ambient_integrable hi)).const_inner
    (𝕜 := ℂ) u)
  change Integrable (fun d => inner ℂ u (operator (rankOneHermitian (ψ d)) v)) Measure.count at hs
  rw [integral_countable hs, lp.inner_eq_tsum]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, rankOneHermitian_operator,
    inner_right_rankOne_apply, eveCoordinate_apply, RCLike.inner_apply, inner_conj_symm]

omit [DecidableEq M] in
theorem pureEveMarginal_smul (c : ℂ) (ψ : EveSpace (Occupation M) E) :
    pureEveMarginal (c • ψ) = ‖c‖ ^ 2 • pureEveMarginal ψ := by
  unfold pureEveMarginal
  simp only [lp.coeFn_smul, Pi.smul_apply, rankOneHermitian_smul_complex]
  exact densityIntegral_smul (pureColumns_integrable ψ)
    (Eventually.of_forall fun _ => rankOneHermitian_positive _) (sq_nonneg _)

theorem opticalPureColumns_integrable (ψ : EveSpace (Occupation M) E) :
    Integrable (fun α => rankOneHermitian (eveBra (opticalCoherent α) ψ)) (opticalMeasure M) := by
  apply (integrable_opticalBra_norm_sq ψ).mono'
  · exact (continuous_rankOneHermitian.comp (continuous_opticalBra_apply ψ)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => (rankOneHermitian_norm _).le

theorem opticalPureColumns_integrable_volume (ψ : EveSpace (Occupation M) E) :
    Integrable (fun α : Amplitudes M => rankOneHermitian (eveBra (opticalCoherent α) ψ)) volume := by
  apply (integrable_opticalBra_norm_sq_volume ψ).mono'
  · exact (continuous_rankOneHermitian.comp (continuous_opticalBra_apply ψ)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => (rankOneHermitian_norm _).le

/-- Full-space optical resolution identifies the marginal of the actual
pure vector with its countable coefficient-column construction. -/
theorem pureMarginal_eq_opticalDensityIntegral (ψ : EveSpace (Occupation M) E) :
    pureEveMarginal ψ =
      densityIntegral (fun α => rankOneHermitian (eveBra (opticalCoherent α) ψ))
        (opticalMeasure M) := by
  apply operator_injective
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [pureEveMarginal_inner, densityIntegral_operator (opticalPureColumns_integrable ψ)
    (Eventually.of_forall fun _ => rankOneHermitian_positive _),
    ambientIntegral_inner (opticalPureColumns_integrable ψ)]
  calc
    _ = ∫ α, conj (opticalAmplitude (eveCoordinate v ψ) α) *
        opticalAmplitude (eveCoordinate u ψ) α ∂opticalMeasure M :=
      (integral_opticalAmplitude_inner _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with α
      rw [rankOneHermitian_operator, inner_right_rankOne_apply,
        ← inner_conj_symm (eveBra (opticalCoherent α) ψ) v,
        inner_eveBra, inner_eveBra]
      exact mul_comm _ _

theorem pureMarginal_eq_volumeDensityIntegral (ψ : EveSpace (Occupation M) E) :
    pureEveMarginal ψ = (Real.pi ^ Fintype.card M)⁻¹ •
      densityIntegral (fun α : Amplitudes M => rankOneHermitian (eveBra (opticalCoherent α) ψ))
        volume := by
  apply operator_injective
  rw [pureMarginal_eq_opticalDensityIntegral,
    densityIntegral_operator (opticalPureColumns_integrable ψ)
      (Eventually.of_forall fun _ => rankOneHermitian_positive _),
    map_smul, densityIntegral_operator (opticalPureColumns_integrable_volume ψ)
      (Eventually.of_forall fun _ => rankOneHermitian_positive _)]
  simp only [ambientIntegral, opticalMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.pi ^ Fintype.card M)⁻¹)]

omit [Fintype M] [SeparableSpace E] in
theorem eveBra_occupationKet (ψ : EveSpace (Occupation M) E) (d : Occupation M) :
    eveBra (occupationKet d) ψ = ψ d := by
  apply ext_inner_left ℂ
  intro e
  rw [inner_eveBra, occupationKet_inner_vector, eveCoordinate_apply]

omit [Fintype M] [DecidableEq M] [SeparableSpace E] in
theorem eveBra_eveUnitary (V : Space M ≃ₗᵢ[ℂ] Space M)
    (x : Space M) (ψ : EveSpace (Occupation M) E) :
    eveBra x (eveUnitary V ψ) = eveBra (V.symm x) ψ := by
  apply ext_inner_left ℂ
  intro e
  simp only [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  have he : eveProduct x e = eveUnitary V (eveProduct (V.symm x) e) := by
    rw [eveUnitary_product, V.apply_symm_apply]
  rw [he]
  exact (eveUnitary (E := E) V).inner_map_map _ _

omit [Fintype M] [DecidableEq M] [SeparableSpace E] in
theorem eveCoordinate_eveUnitary (V : Space M ≃ₗᵢ[ℂ] Space M)
    (e : E) (ψ : EveSpace (Occupation M) E) :
    eveCoordinate e (eveUnitary V ψ) = V (eveCoordinate e ψ) := by
  apply ext_inner_left ℂ
  intro x
  rw [← inner_eveBra, eveBra_eveUnitary, inner_eveBra]
  simpa only [V.apply_symm_apply] using (V.inner_map_map (V.symm x) (eveCoordinate e ψ)).symm

omit [DecidableEq M] in
theorem pureEveMarginal_eveUnitary (V : Space M ≃ₗᵢ[ℂ] Space M)
    (ψ : EveSpace (Occupation M) E) : pureEveMarginal (eveUnitary V ψ) = pureEveMarginal ψ := by
  apply operator_injective
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [pureEveMarginal_inner, pureEveMarginal_inner,
    eveCoordinate_eveUnitary, eveCoordinate_eveUnitary, V.inner_map_map]

section Swap
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Transpose the two complete countable occupation registers. -/
def pureTensorSwap : EveSpace (Occupation M) (Space N) ≃ₗᵢ[ℂ]
    EveSpace (Occupation N) (Space M) :=
  (eveBasis (occupationBasis (ι := Occupation N))).repr.trans
    ((occupationReindex (Equiv.prodComm (Occupation N) (Occupation M))).trans
      (eveBasis (occupationBasis (ι := Occupation M))).repr.symm)

omit [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] in
@[simp] theorem pureTensorSwap_apply (ψ : EveSpace (Occupation M) (Space N))
    (d : Occupation M) (e : Occupation N) : pureTensorSwap ψ e d = ψ d e := by
  have h := congrArg (fun w : lp (fun _ : Occupation N × Occupation M => ℂ) 2 => w (e,d))
    ((eveBasis (occupationBasis (ι := Occupation M))).repr.apply_symm_apply
      (occupationReindex (Equiv.prodComm (Occupation N) (Occupation M))
        ((eveBasis (occupationBasis (ι := Occupation N))).repr ψ)))
  simp only [eveBasis_repr, occupationReindex_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] at h
  change inner ℂ (occupationBasis (ι := Occupation M) d) (pureTensorSwap ψ e) =
    inner ℂ (occupationBasis (ι := Occupation N) e) (ψ d) at h
  have hleft : inner ℂ (occupationBasis (ι := Occupation M) d) (pureTensorSwap ψ e) =
      pureTensorSwap ψ e d := (occupationBasis (ι := Occupation M)).repr_apply_apply _ _ |>.symm
  have hright : inner ℂ (occupationBasis (ι := Occupation N) e) (ψ d) = ψ d e :=
    (occupationBasis (ι := Occupation N)).repr_apply_apply _ _ |>.symm
  exact hleft.symm.trans (h.trans hright)

/-- The other actual marginal, with no finite-dimensional honest block. -/
def pureHonestMarginal (ψ : EveSpace (Occupation M) (Space N)) : HermitianTC (Space M) :=
  pureEveMarginal (pureTensorSwap ψ)

omit [DecidableEq M] [DecidableEq N] in
theorem pureHonestMarginal_positive (ψ : EveSpace (Occupation M) (Space N)) :
    Positive (pureHonestMarginal ψ) := pureEveMarginal_positive _

omit [DecidableEq M] [DecidableEq N] in
theorem pureHonestMarginal_trace (ψ : EveSpace (Occupation M) (Space N)) :
    realTrace (pureHonestMarginal ψ) = ‖ψ‖ ^ 2 := by
  rw [pureHonestMarginal, pureEveMarginal_trace, pureTensorSwap.norm_map]

omit [Fintype M] [DecidableEq M] [Fintype N] in
theorem eveCoordinate_swap (ψ : EveSpace (Occupation M) (Space N)) (u : Space M) :
    eveCoordinate u (pureTensorSwap ψ) = eveBra u ψ := by
  apply lp.ext
  funext e
  rw [eveCoordinate_apply, ← occupationKet_inner_vector e, inner_eveBra]
  congr 1
  apply lp.ext
  funext d
  rw [eveCoordinate_apply, occupationKet_inner_vector, pureTensorSwap_apply]

omit [DecidableEq M] in
/-- The conjugate Gram identity with its necessary reversal of arguments. -/
theorem pureHonestMarginal_inner (ψ : EveSpace (Occupation M) (Space N)) (u v : Space M) :
    inner ℂ u (operator (pureHonestMarginal ψ) v) = inner ℂ (eveBra v ψ) (eveBra u ψ) := by
  rw [pureHonestMarginal, pureEveMarginal_inner, eveCoordinate_swap, eveCoordinate_swap]

end Swap
end CVQKD.Purification
