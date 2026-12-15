import CVQKD.Discrete.Projection.Closing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)
  [SeparableSpace E]

variable {V Tag Key F A : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F] [Fintype A]
  [DecidableEq Tag] [DecidableEq Key] [Nonempty Key] {q : Quantization} {t : ℕ}

theorem Tests.extract_from_cells (D : Code n m t q) {B d : ℝ} (hB : 0 < B)
    {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hq : ∀ z, Positive (f z)) (hm : totalTrace (sampleMeasure n m) f ≤ 1)
    (hc : CellBound D.blocks q f B)
    (hd : (∫ z, ‖dataField P.score C M N z - f z‖ ∂sampleMeasure n m) ≤ d)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks (Public n t q V Tag) E))
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - Real.logb 2 B - (t : ℝ) -
      (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    let R := D.checked P.score w hw tag
    jointError p h (rawPair R (sampleMeasure n m) (fullData C N)) abort ≤
      ((2 : ℝ)^r)⁻¹ + d + ε/2 := by
  let R := D.checked P.score w hw tag
  have hs : ∀ z j x, x ∉ scoreEvent P.score → R.weight ((z,z),j) x = 0 := by
    intro z j x hx
    simp only [R,Code.checked,verified,D.match_pass P.score z j.1 x hx,zero_mul]
  have hi := P.actual_integrable N
  rw [← restrict_fullData C M N P.score] at hi hd
  let a := B * (2 : ℝ)^(t+r) / (2 : ℝ)^(2*n)
  have he := matching_extraction R (integrable_fullData C N)
    (Eventually.of_forall (fullData_positive C N)) (fullData_mass C N).le
    (scoreEvent P.score) hs hi hf (Eventually.of_forall hq) hd
    (by positivity) (verified_errors (D.kernel P.score) w hw tag hv) p hp h hh abort
    (by unfold a; positivity : 0 ≤ a)
  have hz : cellCost D.blocks q f B ≤ 0 := by
    simpa using cellCost_witness D.blocks q f hf (Eventually.of_forall hq) hm hc
  have ha := (D.cell_smoothing P.score w hw tag hB.le r htag hf (Eventually.of_forall hq)).trans hz
  have hl : (1/2 : ℝ) * Real.sqrt ((2:ℝ)^ell * a) ≤ ε/2 := by
    apply key_length_pa_bound ell t r B ((2:ℝ)^(2*n)) ε hB (by positivity) hε
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    push_cast
    simpa only [mul_one] using hlen
  rw [hkey,htag,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at he
  refine he.trans (add_le_add ?_ hl)
  exact add_le_of_nonpos_right ha

end CVQKD.Discrete
