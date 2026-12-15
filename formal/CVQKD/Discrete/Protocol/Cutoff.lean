import CVQKD.Discrete.Protocol.Columns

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

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

theorem sample_integral (f : Sample n m → ℝ) (hf : Integrable f (sampleMeasure n m)) :
    (∫ z, f z ∂sampleMeasure n m) = ∑ r : Words n m, ∫ y, (Real.pi ^ n)⁻¹ * f (y,r) := by
  rw [sampleMeasure, integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top] at hf
  rw [sampleMeasure,integral_smul_measure, ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_prod_symm _ hf, integral_count, Finset.mul_sum,inv_pow]
  simp_rw [integral_const_mul]

variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)

def sourceInput : HermitianTC (Joint n E) :=
  ofPositive (attacked C M N) (attacked_positive C M N)

theorem source_positive : Positive (sourceInput C M N) := attacked_positive C M N

theorem source_trace : realTrace (sourceInput C M N) = 1 := by
  change (trace (attacked C M N)).re = 1
  rw [attacked_trace,Complex.one_re]

def dataField (z : Sample n m) : HermitianTC E :=
  readDensity T (samplingMap C M) z (sourceInput C M N)

theorem dataField_actual (r : Words n m) (y : Outcome n) :
    (Real.pi ^ n)⁻¹ • dataField T C M N (y,r) =
      (T.accepted r).indicator (prepareMeasure C N r) y := by
  apply operator_injective
  change (toTC _).val = (toTC _).val
  rw [accepted_exact C N T M, dataField, readDensity_eq, map_smul]
  by_cases hy : y ∈ T.accepted r
  · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy]
    rfl
  · simp [Set.indicator_of_notMem hy]

variable [SeparableSpace E]

theorem dataField_mass (hi : Integrable (dataField T C M N) (sampleMeasure n m)) :
    (∫ z, realTrace (dataField T C M N z) ∂sampleMeasure n m) ≤ 1 := by
  rw [sample_integral (fun z => realTrace (dataField T C M N z)) (traceCLM.integrable_comp hi)]
  refine le_trans (le_of_eq ?_) (accepted_mass_le_one C N T)
  apply Finset.sum_congr rfl
  intro r _
  apply integral_congr_ae
  filter_upwards with y
  rw [← dataField_actual T C M N, map_smul, smul_eq_mul]

/-- Energy truncation for data that passed all tests. The low-energy state
can have accepted mass greater than one. Only the original mass is used. -/
theorem accepted_cutoff (K : ℕ) {s : ℝ} (hs : 0 ≤ s) (hh : T.h = 1) (ha : T.a = 0)
    (hL : T.DiskBound s (samplingMap C M)) :
    let q := cutoffCharge n K s (T.exponent s)
    (∫ z, ‖dataField T C M N z -
      readDensity T (samplingMap C M) z (photonTruncate K (sourceInput C M N))‖
        ∂sampleMeasure n m) ≤ q + 2 * Real.sqrt q := by
  let R := (1 - evePhotonCutoff K : Joint n E →L[ℂ] Joint n E)
  let I := ContinuousLinearMap.id ℂ (Joint n E)
  let ρ := sourceInput C M N
  let H := symmetricCross ρ I R
  let Φ := readDensity T (samplingMap C M) (E := E)
  let μ := sampleMeasure n m
  have hp := source_positive C M N
  have hi := integrable_read T (samplingMap C M) hs (by rw [hh,ha]; norm_num) hL (E := E)
  have he : sandwichMap I ρ = ρ := by
    apply operator_injective
    simp [I,sandwichMap_operator,sandwich]
  have hI : (∫ z, realTrace (Φ z (sandwichMap I ρ)) ∂μ) ≤ 1 := by
    rw [he]
    exact dataField_mass T C M N (hi ρ)
  have hR := mixed_tail T (samplingMap C M) hs hh ha hL K hp (source_trace C M N).le
  have hR0 : 0 ≤ ∫ z, realTrace (Φ z (sandwichMap R ρ)) ∂μ :=
    integral_nonneg (fun z => (read_positive T _ z (sandwichMap_positive R hp)).trace_nonneg)
  have hRt : Integrable (fun z => realTrace (Φ z (sandwichMap R ρ))) μ :=
    traceCLM.integrable_comp (hi (sandwichMap R ρ))
  have hHt : Integrable (fun z => ‖Φ z H‖) μ := (hi H).norm
  have hx := integral_symmetricCross_norm_le μ Φ (fun z _ h => read_positive T _ z h)
    hp I R (traceCLM.integrable_comp (hi (sandwichMap I ρ))) hRt (hi H).norm
  have hsub : ρ - photonTruncate K ρ = H - sandwichMap R ρ := by
    have hP : (evePhotonCutoff K : Joint n E →L[ℂ] _) = I - R := by
      change _ = (1 : Joint n E →L[ℂ] Joint n E) - (1 - evePhotonCutoff K)
      abel
    rw [photonTruncation_decomposition]
    change sandwichMap R ρ + symmetricCross ρ (evePhotonCutoff K) R = _
    rw [hP]
    change _ + symmetricCrossBilin ρ (I-R) R = _
    rw [map_sub (symmetricCrossBilin ρ) I R, LinearMap.sub_apply]
    change _ + (H - symmetricCross ρ R R) = _
    rw [symmetricCross_self]
    module
  refine le_trans ?_ (add_le_add hR (hx.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ((mul_le_of_le_one_left hR0 hI).trans hR)) (by norm_num))))
  change (∫ z, ‖Φ z ρ - Φ z (photonTruncate K ρ)‖ ∂μ) ≤
    (∫ z, realTrace (Φ z (sandwichMap R ρ)) ∂μ) + ∫ z, ‖Φ z H‖ ∂μ
  rw [← integral_add hRt hHt]
  apply integral_mono ((hi ρ).sub (hi (photonTruncate K ρ))).norm (hRt.add (hi H).norm)
  intro z
  change ‖Φ z ρ - Φ z (photonTruncate K ρ)‖ ≤ realTrace (Φ z (sandwichMap R ρ)) + ‖Φ z H‖
  have hz : ‖Φ z (sandwichMap R ρ)‖ = realTrace (Φ z (sandwichMap R ρ)) :=
    (read_positive T (samplingMap C M) z (sandwichMap_positive R hp)).traceNorm_eq
  rw [← map_sub, hsub, map_sub, add_comm, ← hz]
  exact norm_sub_le _ _

end CVQKD.Discrete
