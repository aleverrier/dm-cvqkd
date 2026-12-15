import CVQKD.Components.MarginalFields
import CVQKD.Components.RetainedDensity
import CVQKD.Purification.PureMarginals

/-! The literal successive Bob/Alice density integrals equal the full opposite
marginal of the original component ket. All honest records and Eve are retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem eveMarginal_eq_jointDensityIntegral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    eveMarginal n Λ = densityIntegral (componentDensity n Set.univ Λ) (volume.prod volume) := by
  have hi : Integrable (componentDensity n Set.univ Λ) (volume.prod volume) :=
    componentDensity_integrable_records n MeasurableSet.univ Λ
  apply operator_injective
  rw [eveMarginal, densityIntegral_operator (bobDensity_integrable n hn Λ hΛ)
      (Filter.Eventually.of_forall (bobDensity_positive n hn Λ hΛ)),
    densityIntegral_operator hi (Filter.Eventually.of_forall (componentDensity_positive n Set.univ Λ))]
  simp only [ambientIntegral]
  rw [integral_prod_symm _ (ambient_integrable hi)]
  apply integral_congr_ae
  filter_upwards [] with y
  exact densityIntegral_operator (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Filter.Eventually.of_forall fun x => componentDensity_positive n Set.univ Λ (x,y))

theorem componentVector_eveMarginal (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    pureEveMarginal (componentVector n Λ) = eveMarginal n Λ := by
  have hi : Integrable (componentDensity n Set.univ Λ) (volume.prod volume) :=
    componentDensity_integrable_records n MeasurableSet.univ Λ
  rw [eveMarginal_eq_jointDensityIntegral n hn Λ hΛ, pureMarginal_eq_volumeDensityIntegral]
  apply operator_injective
  rw [map_smul, densityIntegral_operator (opticalPureColumns_integrable_volume (componentVector n Λ))
      (Filter.Eventually.of_forall fun _ => rankOneHermitian_positive _),
    densityIntegral_operator hi
      (Filter.Eventually.of_forall (componentDensity_positive n Set.univ Λ))]
  simp only [ambientIntegral]
  simp_rw [componentDensity_eq_retainedVector, Set.indicator_univ, map_smul]
  rw [integral_smul]
  simp only [ABModes, Fintype.card_prod, Fintype.card_fin, mul_comm n 2]
  congr 1
  exact ((recordAmplitude_measurePreserving n).integral_comp
    (recordAmplitudeMeasurableEquiv n).measurableEmbedding
    (fun α => operator (rankOneHermitian (eveBra (opticalCoherent α) (componentVector n Λ))))).symm

end CVQKD.Components
