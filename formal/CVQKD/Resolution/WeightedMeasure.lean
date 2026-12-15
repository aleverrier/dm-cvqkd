import CVQKD.Resolution.Integrability

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

def weightedDensity (n : ℕ) (A : ParameterMatrix) : ℝ :=
  Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)

def weightedMeasure (n : ℕ) : Measure ParameterMatrix :=
  ((volume : Measure ParameterMatrix).restrict matrixBall).withDensity
    (fun A => ENNReal.ofReal (weightedDensity n A))

@[fun_prop] theorem continuous_weightedDensity (n : ℕ) : Continuous (weightedDensity n) :=
  continuous_const.mul (continuous_normalizingDeterminant.pow (n - 4))

theorem weightedDensity_nonneg {n : ℕ} (hn : 4 ≤ n) {A : ParameterMatrix}
    (hA : A ∈ matrixBall) : 0 ≤ weightedDensity n A := by
  exact mul_nonneg (div_nonneg (Gaussian.aN_nonneg hn) (pow_nonneg Real.pi_pos.le _))
    (pow_nonneg (normalizingDeterminant_pos_of_mem hA).le _)

theorem integrableOn_weightedDensity (n : ℕ) :
    IntegrableOn (weightedDensity n) matrixBall volume := by
  exact ((continuous_weightedDensity n).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ParameterMatrix) 1)).mono_set matrixBall_subset_closedBall

theorem weightedMeasure_finite {n : ℕ} (hn : 4 ≤ n) :
    IsFiniteMeasure (weightedMeasure n) := by
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable
    (continuous_weightedDensity n).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
        exact weightedDensity_nonneg hn hA)).mpr (integrableOn_weightedDensity n)

theorem integral_weightedMeasure {n : ℕ} (hn : 4 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ParameterMatrix → E) :
    (∫ A, f A ∂weightedMeasure n) = ∫ A in matrixBall, weightedDensity n A • f A := by
  unfold weightedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_weightedDensity n).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
  rw [ENNReal.toReal_ofReal (weightedDensity_nonneg hn hA)]

theorem integrable_rawSectorMatrixElement_weightedMeasure {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) :
    Integrable (rawSectorMatrixElement n k l u v) (weightedMeasure n) := by
  unfold weightedMeasure
  apply (integrable_withDensity_iff_integrable_smul'
    (continuous_weightedDensity n).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
  apply (integrableOn_weighted_rawSectorMatrixElement n k l u v).congr
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
  rw [ENNReal.toReal_ofReal (weightedDensity_nonneg hn hA)]
  rfl

theorem integral_sectorMatrixElement_eq_weightedMeasure {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) :
    (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) =
      ∫ A, rawSectorMatrixElement n k l u v A ∂weightedMeasure n := by
  rw [integral_sectorMatrixElement_eq_weighted hn, integral_weightedMeasure hn]
  rfl

end CVQKD.Resolution
