import CVQKD.Channels.Algebra
import CVQKD.Parallel.SourceReplacement.Vector
import CVQKD.Purification.EveCutoff
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Order.Filter.AtTopBot.Prod

/-! Finite Alice-coordinate approximations of the actual full optical source.
The approximation parameter is sent to infinity and imposes no attack cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace

/-- Absolute summability of the specified geometric source coefficients. -/
theorem summable_sourceCoeff_norm (n : ℕ) (p : Parameter) :
    Summable (fun d : Occupation (Fin n) => ‖sourceCoeff n p d‖) := by
  have hs := (hasSum_geometric_of_lt_one p.pos.le p.lt_one).mul_left
    (Real.sqrt (1 - p.val ^ 2))
  have he (d : Occupation (Fin n)) : ‖sourceCoeff n p d‖ =
      ∏ i, Real.sqrt (1 - p.val ^ 2) * p.val ^ d i := by
    simp only [sourceCoeff, norm_prod, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg p.pos.le]
  have hf : Summable (fun k : ℕ => ‖Real.sqrt (1 - p.val ^ 2) * p.val ^ k‖) := by
    simpa only [Real.norm_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg p.pos.le _))] using hs.summable
  simpa only [he] using (hasSum_occupation_prod
    (fun _ : Fin n => fun k => Real.sqrt (1 - p.val ^ 2) * p.val ^ k)
    (fun _ => Real.sqrt (1 - p.val ^ 2) * (1 - p.val)⁻¹)
    (fun _ => hf) (fun _ => hs)).summable

def cutoffSet (M : Type*) [Fintype M] [DecidableEq M] (L : ℕ) : Finset (Occupation M) :=
  (Finset.univ : Finset (CutoffIndex M L)).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_cutoffSet (M : Type*) [Fintype M] [DecidableEq M]
    (L : ℕ) (d : Occupation M) : d ∈ cutoffSet M L ↔ d.degree ≤ L := by
  simp only [cutoffSet, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · intro hd
    exact ⟨⟨d, hd⟩, rfl⟩

theorem cutoffSet_tendsto (M : Type*) [Fintype M] [DecidableEq M] :
    Tendsto (cutoffSet M) atTop atTop := by
  apply Monotone.tendsto_atTop_atTop
  · intro K L hKL d hd
    exact (mem_cutoffSet M L d).mpr ((mem_cutoffSet M K d).mp hd |>.trans hKL)
  · intro s
    refine ⟨s.sup (fun d => d.degree), ?_⟩
    intro d hd
    exact (mem_cutoffSet M _ d).mpr (Finset.le_sup (f := fun d => d.degree) hd)

theorem cutoffSquares_tendsto (M : Type*) [Fintype M] [DecidableEq M] :
    Tendsto (fun L => cutoffSet M L ×ˢ cutoffSet M L) atTop atTop := by
  have hd : Tendsto (fun s : Finset (Occupation M) => (s, s)) atTop atTop :=
    tendsto_atTop_diagonal
  have hp : Tendsto (fun s : Finset (Occupation M) × Finset (Occupation M) => s.1 ×ˢ s.2)
      atTop atTop := tendsto_finsetProd_atTop
  simpa only [Function.comp_def] using hp.comp (hd.comp (cutoffSet_tendsto M))

variable {M G : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem eveCutoffInclude_insert (L : ℕ) (a : CutoffIndex M L) :
    (eveCutoffInclude (M := M) (E := G) L).toContinuousLinearMap ∘L (insert (F := G) a) =
      eveKet (E := G) (occupationKet a.val) := by
  apply ContinuousLinearMap.ext
  intro e
  apply lp.ext
  funext d
  change eveCutoffInclude (M := M) (E := G) L (insert a e) d =
    eveProduct (occupationKet a.val) e d
  rw [eveCutoffInclude_apply, eveProduct_apply, occupationKet_apply]
  by_cases hd : d = a.val
  · subst d
    rw [dif_pos a.property]
    simp [insert_apply]
  · by_cases hL : d.degree ≤ L
    · rw [dif_pos hL]
      have ha : (⟨d, hL⟩ : CutoffIndex M L) ≠ a := fun h => hd (congrArg Subtype.val h)
      simp only [insert_apply, if_neg ha, if_neg hd, zero_smul]
    · simp only [dif_neg hL, if_neg hd, zero_smul]

theorem evePhotonCutoff_eq_sum (L : ℕ) (v : EveSpace (Occupation M) G) :
    evePhotonCutoff L v = ∑ d ∈ cutoffSet M L,
      lp.single (E := fun _ : Occupation M => G) 2 d (v d) := by
  change eveCutoffInclude L (eveCutoffCoordinates L v) = _
  simp only [cutoffSet, Finset.sum_map, Function.Embedding.coeFn_mk]
  change (∑ a : CutoffIndex M L, lp.single (E := fun _ : Occupation M => G)
    2 a.val (eveCutoffCoordinates L v a)) = _
  simp only [eveCutoffCoordinates_apply]

theorem evePhotonCutoff_tendsto (v : EveSpace (Occupation M) G) :
    Tendsto (fun L => evePhotonCutoff L v) atTop (nhds v) := by
  simpa only [evePhotonCutoff_eq_sum, SummationFilter.unconditional, Function.comp_def] using
    (lp.hasSum_single (show (2 : ENNReal) ≠ ⊤ by norm_num) v).comp (cutoffSet_tendsto M)

omit [Fintype M] in
theorem occupationBraKet (i j : Occupation M) :
    (eveBra (E := G) (occupationKet i)) ∘L eveKet (occupationKet j) =
      if i = j then 1 else 0 := by
  classical
  ext e
  simp only [comp_apply, eveKet_apply, eveBra_product, occupationKet_inner]
  split_ifs <;> simp

omit [Fintype M] [DecidableEq M] in
theorem eveBraKet (x y : Space M) :
    (eveBra (E := G) x) ∘L eveKet y = inner ℂ x y • (1 : G →L[ℂ] G) := by
  ext e
  simp only [comp_apply, eveKet_apply, eveBra_product, smul_apply, one_apply_eq_self]

end CVQKD.Channels
