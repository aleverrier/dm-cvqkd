import CVQKD.Channels.SourceState
import CVQKD.TraceClass.PositiveSeries
import CVQKD.VirtualSymmetry.CanonicalComparisonBase

/-! Exact conditional mixed source identity. Limits of channel inputs use the
genuine Hermitian trace norm and its proved continuous channel action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def conditionalCutoff (n : ℕ) (p : Parameter) (L : ℕ) (x : Space (Fin n)) : Space (Fin n) :=
  eveBra x (evePhotonCutoff L (source n p))

theorem sourceBra_single (n : ℕ) [DecidableEq (Occupation (Fin n))]
    (x : Space (Fin n)) (d : Occupation (Fin n)) (v : G) :
    eveBra x (lp.single (E := fun _ : Occupation (Fin n) => G) 2 d v) = conj (x d) • v := by
  have he : lp.single (E := fun _ : Occupation (Fin n) => G) 2 d v =
      eveProduct (occupationKet d) v := by
    apply lp.ext
    funext a
    simp only [eveProduct_apply, occupationKet_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [he, eveBra_product, ← inner_conj_symm (𝕜 := ℂ) x (occupationKet d), occupationKet_inner_vector]

theorem conditionalCutoff_eq_sum (n : ℕ) (p : Parameter) (L : ℕ) (x : Space (Fin n)) :
    conditionalCutoff n p L x = ∑ d ∈ cutoffSet (Fin n) L,
      (sourceCoeff n p d * conj (x d)) • occupationKet d := by
  simp only [conditionalCutoff, evePhotonCutoff_eq_sum, map_sum, sourceBra_single,
    source_apply, smul_smul]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_comm]

theorem conditionalCutoff_tendsto (n : ℕ) (p : Parameter) (x : Space (Fin n)) :
    Tendsto (fun L => conditionalCutoff n p L x) atTop (nhds (eveBra x (source n p))) :=
  (eveBra x).continuous.tendsto _ |>.comp (evePhotonCutoff_tendsto (source n p))

theorem sourceEntry_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Space (Fin n)) (i j : Occupation (Fin n)) :
    crossMap (eveBra x) (eveBra x) (sourceEntry n p N i j) =
      N.map (rankOneTC ((sourceCoeff n p i * conj (x i)) • occupationKet i)
        ((sourceCoeff n p j * conj (x j)) • occupationKet j)) := by
  have hbra (a : Occupation (Fin n)) : inner ℂ x (occupationKet a) = conj (x a) := by
    rw [← inner_conj_symm (𝕜 := ℂ) x (occupationKet a), occupationKet_inner_vector]
  rw [sourceEntry, map_smul, crossMap_comp, eveBraKet, eveBraKet, rankOneTC_smul, map_smul]
  apply Subtype.ext
  ext v
  simp only [crossMap_val, Submodule.coe_smul, smul_apply, comp_apply,
    map_smulₛₗ, adjoint_one, one_apply_eq_self,
    hbra, map_mul, starRingEnd_apply, smul_smul]
  match_scalars
  change sourceCoeff n p i * conj (sourceCoeff n p j) * (conj (conj (x j)) * conj (x i)) * 1 =
    sourceCoeff n p i * conj (x i) * (conj (sourceCoeff n p j) * conj (conj (x j))) * 1
  ring

theorem finiteSourceOutput_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) (x : Space (Fin n)) :
    crossMap (eveBra x) (eveBra x) (finiteSourceOutput n p N L) =
      N.map (rankOneTC (conditionalCutoff n p L x) (conditionalCutoff n p L x)) := by
  rw [finiteSourceOutput_eq_sum, conditionalCutoff_eq_sum, rankOneTC_sum]
  simp only [map_sum, sourceEntry_conditional]

theorem sourceOperator_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Space (Fin n)) :
    ambientCross (eveBra x) (eveBra x) (sourceOperator n p N) =
      operator (N.hermitian (rankOneHermitian (eveBra x (source n p)))) := by
  have hleft := (ambientCross (eveBra (E := G) x) (eveBra x)).continuous.tendsto
    (sourceOperator n p N) |>.comp (finiteSourceOutput_operator_tendsto n p N)
  have hright := (operatorCLM (H := G)).continuous.tendsto
    (N.hermitian (rankOneHermitian (eveBra x (source n p)))) |>.comp
    ((N.hermitian.continuous.tendsto _).comp
      (continuous_rankOneHermitian.tendsto _ |>.comp (conditionalCutoff_tendsto n p x)))
  have he (L : ℕ) : ambientCross (eveBra (E := G) x) (eveBra x)
      (finiteSourceOutput n p N L).val =
      operator (N.hermitian (rankOneHermitian (conditionalCutoff n p L x))) := by
    exact congrArg (fun T : TC G => T.val) (finiteSourceOutput_conditional n p N L x)
  simp only [Function.comp_def, he] at hleft
  exact tendsto_nhds_unique hleft hright

/-- Every full Alice bra commutes with the constructed mixed source action. -/
theorem sourceState_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Space (Fin n)) :
    sandwichMap (eveBra x) (sourceState n p N) =
      N.hermitian (rankOneHermitian (eveBra x (source n p))) := by
  apply operator_injective
  exact sourceOperator_conditional n p N x

/-- Exact optical source replacement before Bob's measurement, retaining the
entire channel output and the literal conjugated prepared amplitude. -/
theorem sourceState_alice (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Outcome n) :
    sandwichMap (eveBra (opticalCoherent x)) (sourceState n p N) =
      conditionalScalar n p x ^ 2 •
        N.hermitian (rankOneHermitian (opticalCoherent (preparation n p x))) := by
  rw [sourceState_conditional, aliceBra_source, rankOneHermitian_smul_complex, map_smul]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end CVQKD.Channels
