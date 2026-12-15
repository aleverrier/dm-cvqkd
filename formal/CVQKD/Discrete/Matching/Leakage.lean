import CVQKD.Discrete.Matching.Charge
import CVQKD.Discrete.Matching.Cost
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete


open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {V Tag : Type*} [Fintype V] [Fintype Tag] [DecidableEq Tag]
  (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

/-- Public seed weights are part of the reference. Only the syndrome
and tag alphabets multiply its total trace. -/
def publicCell (t : ℕ) (Tag : Type*) (w : V → ℝ) (A : ℝ)
    (S : Announcement n q → HermitianTC E) (j : Public n t q V Tag) :=
  rawFactor n w j.2.1 • A • S j.1.1

include hw in
omit [DecidableEq Tag] [SeparableSpace E] in
theorem publicCell_trace {A : ℝ} (ha : 0 ≤ A) (S : Announcement n q → HermitianTC E)
    (ht : (∑ c, realTrace (S c)) ≤ 1) (t r : ℕ) (htag : Fintype.card Tag = 2^r) :
    (∑ j, realTrace (publicCell t Tag w A S j)) ≤ A * (2 : ℝ)^(t+r) / (2 : ℝ)^(2*n) := by
  have he (c : Announcement n q) :
      ∑ v, ((Fintype.card Tag : ℝ) * (rawFactor n w v * (A * realTrace (S c)))) =
      (2 : ℝ)^r / (2 : ℝ)^(2*n) * (A * realTrace (S c)) := by
    simp only [← Finset.mul_sum,← Finset.sum_mul,rawFactor, ← Finset.sum_div,hw.2,htag,
      Nat.cast_pow,Nat.cast_ofNat]
    ring
  simp only [Fintype.sum_prod_type,publicCell,map_smul,smul_eq_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,he,syndrome_card,Nat.cast_pow,Nat.cast_ofNat,← Finset.mul_sum]
  rw [pow_add]
  refine le_trans ?_ (show A * ((2 : ℝ)^t * 2^r) / 2^(2*n) * (∑ c, realTrace (S c)) ≤ _
    from mul_le_of_le_one_right (by positivity) ht)
  exact le_of_eq (by ring)

theorem Code.cell_smoothing {A : ℝ} (ha : 0 ≤ A) (r : ℕ) (htag : Fintype.card Tag = 2^r)
    {g : Sample n m → HermitianTC E} (hg : Integrable g (sampleMeasure n m))
    (hq : ∀ᵐ x ∂sampleMeasure n m, Positive (g x)) :
    smoothingCost (correctRaw (D.checked T w hw tag) (sampleMeasure n m) g)
      (A * (2 : ℝ)^(t+r) / (2 : ℝ)^(2*n)) ≤ cellCost D.blocks q g A := by
  apply le_csInf (cellCost_nonempty _ _ _ _)
  rintro d ⟨f,hf,hp,hm,⟨S,hs,ht,hd⟩,rfl⟩
  let R := D.checked T w hw tag
  let W := correctRaw R (sampleMeasure n m) f
  let B := publicCell t Tag w A S
  refine le_trans (smoothing_witness _ W (diagonalAssembly B) ?_ ?_ ?_ ?_ ?_)
    (correct_contraction R hg hf hq hp)
  · intro z
    exact diagonalAssembly_positive _ (fun j => (correctR R).mapDensity_positive hf hp (z,j))
  · refine le_trans ?_ (((correctR R).mapDensity_trace_le hf hp).trans hm)
    simp only [W,correctRaw,diagonalAssembly_trace,Fintype.sum_prod_type]
    exact le_rfl
  · exact diagonalAssembly_positive _ (fun j =>
      ((hs j.1.1).smul ha).smul (div_nonneg (hw.1 _) (by positivity)))
  · rw [diagonalAssembly_trace]
    exact publicCell_trace w hw ha S ht t r htag
  · intro z
    unfold W correctRaw
    rw [← diagonalAssembly_sub]
    apply diagonalAssembly_positive
    intro j
    rw [← operator_le_iff_positive_sub]
    refine (D.cell_le T w hw tag hf hp z j).trans ?_
    simp only [B,publicCell,map_smul]
    exact smul_le_smul_of_nonneg_left (hd z j.1.1) (div_nonneg (hw.1 _) (by positivity))

end CVQKD.Discrete
