import CVQKD.Channels.SourceSeries

/-! The constructed infinite Alice/channel output is a positive, trace-one
operator in the actual trace class. Full output basis sums include all Eve ranks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem sourceEntry_bra (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G)
    (i j a b : Occupation (Fin n)) :
    ambientCross (eveBra (occupationKet i)) (eveBra (occupationKet j))
      (sourceEntry n p N a b).val =
      if (a, b) = (i, j) then (sourceCoeff n p i * conj (sourceCoeff n p j)) •
        (N.map (rankOneTC (occupationKet i) (occupationKet j))).val else 0 := by
  change ambientCross (eveBra (occupationKet i)) (eveBra (occupationKet j))
    ((sourceCoeff n p a * conj (sourceCoeff n p b)) •
      ambientCross (eveKet (occupationKet a)) (eveKet (occupationKet b))
        (N.map (rankOneTC (occupationKet a) (occupationKet b))).val) = _
  rw [map_smul, ambientCross_comp, occupationBraKet, occupationBraKet]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      simp [ambientCross_apply]
      rfl
    · simp [hb, Ne.symm hb, ambientCross_apply]
  · simp [ha, Ne.symm ha, ambientCross_apply]

theorem sourceOperator_bra (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (i j : Occupation (Fin n)) :
    ambientCross (eveBra (occupationKet i)) (eveBra (occupationKet j))
      (sourceOperator n p N) =
      (sourceCoeff n p i * conj (sourceCoeff n p j)) •
        (N.map (rankOneTC (occupationKet i) (occupationKet j))).val := by
  rw [sourceOperator, (ambientCross (eveBra (E := G) (occupationKet i))
    (eveBra (occupationKet j))).map_tsum (summable_sourceEntry_norm n p N).of_norm]
  simp only [sourceEntry_bra]
  exact tsum_ite_eq (i, j) _

theorem sourceOperator_diagonal (n : ℕ) [DecidableEq (Occupation (Fin n))] (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (i : Occupation (Fin n)) (v : G) :
    (inner ℂ (lp.single 2 i v) (sourceOperator n p N (lp.single 2 i v))).re =
      ‖sourceCoeff n p i‖ ^ 2 *
        (inner ℂ v ((N.map (rankOneTC (occupationKet i) (occupationKet i))).val v)).re := by
  have he : lp.single (E := fun _ : Occupation (Fin n) => G) 2 i v =
      eveKet (E := G) (occupationKet i) v := by
    apply lp.ext
    funext a
    simp only [eveKet_apply, eveProduct_apply, occupationKet_apply,
      lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [he]
  calc
    _ = (inner ℂ v (ambientCross (eveBra (occupationKet i)) (eveBra (occupationKet i))
        (sourceOperator n p N) v)).re := by
      simp only [ambientCross_apply, eveBra, adjoint_adjoint, comp_apply, adjoint_inner_right]
    _ = _ := by
      rw [sourceOperator_bra]
      simp only [smul_apply, inner_smul_right, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]

theorem output_occupation_positiveTrace (n : ℕ)
    (N : SchrodingerCPTP (Space (Fin n)) G) (i : Occupation (Fin n)) :
    positiveOperatorTrace (N.map (rankOneTC (occupationKet i) (occupationKet i))).val = 1 := by
  have hp := N.positive (rankOneTC (occupationKet i) (occupationKet i)) (isPositive_rankOne_self _)
  have hf := (positive_mem_iff hp).mp (N.map (rankOneTC (occupationKet i) (occupationKet i))).property
  have ht := congrArg Complex.re (trace_positive
    (N.map (rankOneTC (occupationKet i) (occupationKet i))) hp)
  simp only [N.trace_preserving, trace_rankOneTC, inner_self_eq_norm_sq_to_K,
    occupationKet_norm, Complex.ofReal_re] at ht
  rw [← ENNReal.ofReal_toReal hf, ← ht]
  norm_num

theorem sourceOperator_positiveTrace (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    positiveOperatorTrace (sourceOperator n p N) = 1 := by
  rw [positiveOperatorTrace_eq_basis (eveBasis (chosenBasis G)) (sourceOperator_positive n p N)]
  simp only [eveBasis_apply]
  rw [ENNReal.tsum_prod']
  simp_rw [sourceOperator_diagonal]
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.tsum_mul_left]
  have hb (i : Occupation (Fin n)) :
      (∑' k, ENNReal.ofReal ((inner ℂ (chosenBasis G k)
        ((N.map (rankOneTC (occupationKet i) (occupationKet i))).val (chosenBasis G k))).re)) = 1 := by
    rw [← positiveOperatorTrace_eq_basis (chosenBasis G)
      (N.positive _ (isPositive_rankOne_self _))]
    exact output_occupation_positiveTrace n N i
  simp_rw [hb, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    (hasSum_sourceCoeff_norm_sq n p).summable, (hasSum_sourceCoeff_norm_sq n p).tsum_eq]
  norm_num

/-- The trace-class element is constructed only after its finite positive trace
has been proved. No completion of the trace-class subtype is presumed. -/
def sourceState (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) :
    HermitianTC (EveSpace (Occupation (Fin n)) G) :=
  ofPositive ⟨sourceOperator n p N,
    (positive_mem_iff (sourceOperator_positive n p N)).mpr
      (by rw [sourceOperator_positiveTrace]; exact ENNReal.one_ne_top)⟩
    (sourceOperator_positive n p N)

@[simp] theorem sourceState_operator (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : operator (sourceState n p N) = sourceOperator n p N := rfl

theorem sourceState_positive (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : Positive (sourceState n p N) :=
  sourceOperator_positive n p N

@[simp] theorem sourceState_trace (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : realTrace (sourceState n p N) = 1 := by
  rw [positive_trace _ (sourceState_positive n p N), sourceState_operator, sourceOperator_positiveTrace]
  norm_num

end CVQKD.Channels
