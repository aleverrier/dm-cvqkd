import CVQKD.Channels.ConditionalSource
import CVQKD.Energy.PhotonTruncation

/-! Genuine trace-norm convergence of the finite Alice-channel approximations.
This uses existing positive square-root-column approximation, not an assumed
completion of the trace-class subtype. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Energy
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {M G : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem evePhotonCutoff_traceNorm_tendsto
    {T : HermitianTC (EveSpace (Occupation M) G)} (hT : Positive T) :
    Tendsto (fun L => sandwichMap (evePhotonCutoff L) T) atTop (nhds T) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs⟩ := exists_columnApprox (chosenBasis (EveSpace (Occupation M) G)) hT
    (by linarith : 0 < ε / 3)
  let S := columnApprox (chosenBasis (EveSpace (Occupation M) G)) T s
  have hS : Tendsto (fun L => sandwichMap (evePhotonCutoff L) S) atTop (nhds S) := by
    simp only [S, columnApprox, map_sum, sandwichMap_rankOneHermitian]
    exact tendsto_finsetSum _ fun i _ =>
      continuous_rankOneHermitian.tendsto _ |>.comp (evePhotonCutoff_tendsto _)
  have hev := (Metric.tendsto_nhds.mp hS) (ε / 3) (by linarith)
  filter_upwards [hev] with L hL
  rw [dist_eq_norm] at hL ⊢
  have hc := sandwichMap_contraction (evePhotonCutoff (M := M) (E := G) L)
    (evePhotonCutoff_norm_le L) (T - S)
  calc
    ‖sandwichMap (evePhotonCutoff L) T - T‖ =
        ‖sandwichMap (evePhotonCutoff L) (T - S) +
          (sandwichMap (evePhotonCutoff L) S - S) + (S - T)‖ := by
      congr 1
      rw [map_sub]
      abel
    _ ≤ ‖sandwichMap (evePhotonCutoff L) (T - S)‖ +
        ‖sandwichMap (evePhotonCutoff L) S - S‖ + ‖S - T‖ := by
      have h₁ := norm_add_le
        (sandwichMap (evePhotonCutoff L) (T - S) +
          (sandwichMap (evePhotonCutoff L) S - S)) (S - T)
      have h₂ := norm_add_le (sandwichMap (evePhotonCutoff L) (T - S))
        (sandwichMap (evePhotonCutoff L) S - S)
      linarith
    _ ≤ ‖T - S‖ + ‖sandwichMap (evePhotonCutoff L) S - S‖ + ‖S - T‖ := by linarith
    _ < ε := by rw [norm_sub_rev S T]; dsimp only [S] at *; linarith

theorem coord_eveCutoffCoordinates (L : ℕ) (a : CutoffIndex M L) :
    (coord (F := G) a) ∘L eveCutoffCoordinates L = eveBra (occupationKet a.val) := by
  have h := congrArg (fun A : G →L[ℂ] EveSpace (Occupation M) G => A.adjoint)
    (eveCutoffInclude_insert (G := G) L a)
  simpa only [adjoint_comp, insert_adjoint, eveCutoffCoordinates, eveBra] using h

omit [Fintype M] [DecidableEq M] in
theorem sourceState_compress (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    compressEve L (toTC (sourceState n p N)) =
      finiteAmplification N.map (CutoffIndex (Fin n) L)
        (rankOneTC (eveCutoffCoordinates L (source n p)) (eveCutoffCoordinates L (source n p))) := by
  apply block_ext
  intro i j
  rw [finiteAmplification_block, block_rankOneTC, eveCutoffCoordinates_apply,
    eveCutoffCoordinates_apply, source_apply, source_apply, rankOneTC_smul, map_smul]
  rw [block, compressEve, crossMap_comp, coord_eveCutoffCoordinates, coord_eveCutoffCoordinates]
  apply Subtype.ext
  exact sourceOperator_bra n p N i.val j.val

omit [Fintype M] [DecidableEq M] in
def finiteSourceState (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    HermitianTC (EveSpace (Occupation (Fin n)) G) :=
  ofPositive (finiteSourceOutput n p N L) (finiteSourceOutput_positive n p N L)

omit [Fintype M] [DecidableEq M] in
theorem sourceState_cutoff (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    sandwichMap (evePhotonCutoff L) (sourceState n p N) = finiteSourceState n p N L := by
  have h := congrArg (includeEve L) (sourceState_compress n p N L)
  rw [includeEve, compressEve, crossMap_comp] at h
  exact operator_injective (congrArg (fun T => T.val) h)

omit [Fintype M] [DecidableEq M] in
/-- Actual finite ancillary channel outputs converge in the security norm. -/
theorem finiteSourceState_traceNorm_tendsto (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    Tendsto (finiteSourceState n p N) atTop (nhds (sourceState n p N)) := by
  simpa only [sourceState_cutoff] using
    evePhotonCutoff_traceNorm_tendsto (sourceState_positive n p N)

end CVQKD.Channels
