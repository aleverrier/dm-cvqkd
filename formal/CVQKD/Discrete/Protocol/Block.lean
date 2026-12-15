import CVQKD.Discrete.Protocol.Preparation

/-! Sampling a tensor power before arbitrary whole-block processing. -/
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


abbrev Words (n m : ℕ) := Fin n → Fin m

def modeProduct (v : Fin n → Mode) : Space (Fin n) :=
  aliceTuple n (finiteOccupationProduct n v)

theorem modeProduct_inner (u v : Fin n → Mode) :
    inner ℂ (modeProduct u) (modeProduct v) = ∏ i, inner ℂ (u i) (v i) := by
  refine Eq.trans ?_ (finiteOccupationProduct_inner n u v)
  exact (occupationReindex (outcomeOccupationCopies n)).inner_map_map _ _

theorem modeProduct_norm (v : Fin n → Mode) :
    ‖modeProduct v‖ ^ 2 = ∏ i, ‖v i‖ ^ 2 := by
  refine Eq.trans ?_ (finiteOccupationProduct_norm_sq n v)
  exact congrArg (fun r : ℝ => r ^ 2) ((occupationReindex (outcomeOccupationCopies n)).norm_map _)

theorem modeProduct_sum (a : Fin n → Fin m → ℂ) (v : Fin m → Mode) :
    modeProduct (fun i => ∑ j, a i j • v j) =
      ∑ k : Words n m, (∏ i, a i (k i)) • modeProduct (fun i => v (k i)) := by
  unfold modeProduct
  simp_rw [← map_smul, ← map_sum]
  apply congrArg (aliceTuple n)
  apply lp.ext
  funext u
  simp only [finiteOccupationProduct_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Fintype.prod_sum, Finset.prod_mul_distrib]

def numberProduct (k : Words n m) : Space (Fin n) :=
  modeProduct (fun i => numberEmbed m (unitLevel (k i)))

theorem numberProduct_inner (k j : Words n m) :
    inner ℂ (numberProduct k) (numberProduct j) = if k = j then 1 else 0 := by
  simp only [numberProduct, modeProduct_inner, numberEmbed_unit, oneModeBasis_inner,
    Fin.val_inj, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, forall_const,
    funext_iff]

def aliceSample (L : Levels m →L[ℂ] Levels m) (r : Words n m) : Space (Fin n) :=
  aliceTuple n (tupleSample L r)

theorem aliceSample_inner (L : Levels m →L[ℂ] Levels m) (r k : Words n m) :
    inner ℂ (aliceSample L r) (numberProduct k) = ∏ i, entry L (r i) (k i) := by
  change inner ℂ (modeProduct (fun i => sampleKet L (r i))) (numberProduct k) = _
  rw [numberProduct, modeProduct_inner]
  apply Finset.prod_congr rfl
  intro i _
  rw [sampleKet_inner, ← comp_apply (numberExtract m), numberExtract_embed, id_apply]
  rfl

variable (C : Constellation m) (K : Mixing m)

def wordProb (r : Words n m) : ℝ := ∏ i, C.p (r i)

def sent (r : Words n m) : Outcome n := WithLp.toLp 2 (fun i => C.α (r i))

theorem wordProb_nonneg (r : Words n m) : 0 ≤ wordProb C r :=
  Finset.prod_nonneg (fun _ _ => C.nonneg _)

theorem wordProb_total (n : ℕ) : ∑ r : Words n m, wordProb C r = 1 := by
  rw [show (∑ r : Words n m, wordProb C r) = ∏ _i : Fin n, ∑ j, C.p j from
    (Fintype.prod_sum (fun _ : Fin n => fun j : Fin m => C.p j)).symm]
  simp [C.total]

def sourceBlock (n : ℕ) : Blocks (Words n m) (Space (Fin n)) :=
  WithLp.toLp 2 (fun k => modeProduct (fun i => virtualRow C K (k i)))

theorem sourceBlock_normalized (n : ℕ) : ‖sourceBlock C K n‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [sourceBlock, WithLp.ofLp_toLp, modeProduct_norm]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun k : Fin m => ‖virtualRow C K k‖ ^ 2)]
  simp [virtualRow_normalized]

theorem physical_product (r : Words n m) :
    modeProduct (fun i => physicalRow C (r i)) =
      (Real.sqrt (wordProb C r) : ℂ) • opticalCoherent (sent C r) := by
  rw [← aliceTuple_coherent (sent C r), ← map_smul]
  unfold modeProduct
  apply congrArg (aliceTuple n)
  apply lp.ext
  funext u
  simp only [tupleCoherent, physicalRow, finiteOccupationProduct_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, wordProb,
    Real.sqrt_prod _ (fun i _ => C.nonneg (r i)), Complex.ofReal_prod, sent, WithLp.ofLp_toLp]

theorem exact_block_preparation (r : Words n m) :
    ∑ k : Words n m, inner ℂ (aliceSample (samplingMap C K) r) (numberProduct k) •
      (sourceBlock C K n k) = (Real.sqrt (wordProb C r) : ℂ) • opticalCoherent (sent C r) := by
  simp only [aliceSample_inner, sourceBlock, WithLp.ofLp_toLp]
  refine Eq.trans ?_ (physical_product C r)
  rw [← modeProduct_sum (fun i j => entry (samplingMap C K) (r i) j) (virtualRow C K)]
  exact congrArg modeProduct (funext fun i => exact_preparation C K (r i))

end CVQKD.Discrete
