import CVQKD.Channels.SourceApproximation
import CVQKD.Purification.FullCopyTensor

/-! The actual mixed retained-Alice source is first constructed in complete
bounded operators. Positivity and its exact positive trace will establish its
membership in trace class, without assuming that subtype complete. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def sourceEntry (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G)
    (i j : Occupation (Fin n)) : TC (EveSpace (Occupation (Fin n)) G) :=
  (sourceCoeff n p i * conj (sourceCoeff n p j)) •
    crossMap (eveKet (occupationKet i)) (eveKet (occupationKet j))
      (N.map (rankOneTC (occupationKet i) (occupationKet j)))

theorem sourceEntry_norm_le (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (i j : Occupation (Fin n)) :
    ‖(sourceEntry n p N i j).val‖ ≤ 4 * (‖sourceCoeff n p i‖ * ‖sourceCoeff n p j‖) := by
  have hi : ‖eveKet (E := G) (occupationKet i)‖ ≤ 1 := by
    simpa only [occupationKet_norm] using eveKet_norm_le (E := G) (occupationKet i)
  have hj : ‖eveKet (E := G) (occupationKet j)‖ ≤ 1 := by
    simpa only [occupationKet_norm] using eveKet_norm_le (E := G) (occupationKet j)
  have hN := N.unit_cross_operator_norm_le (occupationKet i) (occupationKet j)
    (occupationKet_norm n i) (occupationKet_norm n j)
  have hx := ambientCross_norm_le (eveKet (E := G) (occupationKet i))
    (eveKet (occupationKet j)) (N.map (rankOneTC (occupationKet i) (occupationKet j))).val
  have hb : ‖ambientCross (eveKet (E := G) (occupationKet i))
      (eveKet (occupationKet j)) (N.map (rankOneTC (occupationKet i) (occupationKet j))).val‖ ≤ 4 := by
    calc
      _ ≤ (‖eveKet (E := G) (occupationKet i)‖ * ‖eveKet (E := G) (occupationKet j)‖) *
          ‖(N.map (rankOneTC (occupationKet i) (occupationKet j))).val‖ := hx
      _ ≤ (1 * 1) * 4 := by gcongr
      _ = 4 := by norm_num
  change ‖(sourceCoeff n p i * conj (sourceCoeff n p j)) •
    ambientCross (eveKet (E := G) (occupationKet i)) (eveKet (occupationKet j))
      (N.map (rankOneTC (occupationKet i) (occupationKet j))).val‖ ≤ _
  rw [norm_smul, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (norm_nonneg (sourceCoeff n p i)) (norm_nonneg (sourceCoeff n p j)))).trans_eq
      (by ring)

theorem summable_sourceEntry_norm (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    Summable (fun ij : Occupation (Fin n) × Occupation (Fin n) =>
      ‖(sourceEntry n p N ij.1 ij.2).val‖) :=
  (((summable_sourceCoeff_norm n p).mul_of_nonneg (summable_sourceCoeff_norm n p)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left 4).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun ij => sourceEntry_norm_le n p N ij.1 ij.2)

def sourceOperator (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) :
    EveSpace (Occupation (Fin n)) G →L[ℂ] EveSpace (Occupation (Fin n)) G :=
  ∑' ij : Occupation (Fin n) × Occupation (Fin n), (sourceEntry n p N ij.1 ij.2).val

theorem hasSum_sourceEntry (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    HasSum (fun ij : Occupation (Fin n) × Occupation (Fin n) =>
      (sourceEntry n p N ij.1 ij.2).val) (sourceOperator n p N) :=
  (summable_sourceEntry_norm n p N).of_norm.hasSum

/-- The literal finite ancillary channel applied to the finite source vector,
then isometrically included into the full Alice/output Hilbert space. -/
def finiteSourceOutput (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    TC (EveSpace (Occupation (Fin n)) G) :=
  includeEve L (finiteAmplification N.map (CutoffIndex (Fin n) L)
    (rankOneTC (eveCutoffCoordinates L (source n p)) (eveCutoffCoordinates L (source n p))))

theorem finiteSourceOutput_positive (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    (finiteSourceOutput n p N L).val.IsPositive := by
  let v : Blocks (CutoffIndex (Fin n) L) (Space (Fin n)) :=
    eveCutoffCoordinates L (source n p)
  have hp := N.completely_positive (CutoffIndex (Fin n) L)
    (rankOneTC v v) (isPositive_rankOne_self v)
  exact sandwich_positive (eveCutoffInclude (M := Fin n) (E := G) L).toContinuousLinearMap hp

theorem finiteSourceOutput_trace (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    trace (finiteSourceOutput n p N L) =
      ((∑ d ∈ cutoffSet (Fin n) L, ‖sourceCoeff n p d‖ ^ 2 : ℝ) : ℂ) := by
  rw [finiteSourceOutput, includeEve_trace, N.finiteAmplification_trace,
    trace_rankOneTC, inner_self_eq_norm_sq_to_K]
  norm_cast
  simp only [PiLp.norm_sq_eq_of_L2, eveCutoffCoordinates_apply, source_apply,
    norm_smul, occupationKet_norm, mul_one, cutoffSet, Finset.sum_map,
    Function.Embedding.coeFn_mk]
  rfl

theorem finiteSourceOutput_eq_sum (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    finiteSourceOutput n p N L =
      ∑ i ∈ cutoffSet (Fin n) L, ∑ j ∈ cutoffSet (Fin n) L, sourceEntry n p N i j := by
  change includeEve L (assemble (fun i j => N.map (block
    (rankOneTC (eveCutoffCoordinates L (source n p)) (eveCutoffCoordinates L (source n p)))
      i j))) = _
  simp only [assemble, includeEve, map_sum, cutoffSet, Finset.sum_map,
    Function.Embedding.coeFn_mk]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [block_rankOneTC, eveCutoffCoordinates_apply, source_apply,
    rankOneTC_smul, map_smul, crossMap_comp, eveCutoffInclude_insert, sourceEntry]

theorem finiteSourceOutput_operator_tendsto (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    Tendsto (fun L => (finiteSourceOutput n p N L).val) atTop (nhds (sourceOperator n p N)) := by
  have h := (hasSum_sourceEntry n p N).comp (cutoffSquares_tendsto (Fin n))
  simpa only [finiteSourceOutput_eq_sum, Submodule.coe_sum,
    Function.comp_def, Finset.sum_product, SummationFilter.unconditional] using h

theorem sourceOperator_positive (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : (sourceOperator n p N).IsPositive := by
  apply (nonneg_iff_isPositive _).mp
  exact isClosed_Ici.mem_of_tendsto (finiteSourceOutput_operator_tendsto n p N)
    (Eventually.of_forall fun L => (nonneg_iff_isPositive _).mpr (finiteSourceOutput_positive n p N L))

end CVQKD.Channels
