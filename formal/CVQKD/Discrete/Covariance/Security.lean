import CVQKD.Discrete.Covariance.Bound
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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

/-- Use the identity effect for a vacuum conditional state. Zero
eigenvalues contribute no mass to the overlap with its columns. -/
def geometricRatio (t x : ℝ) : ℝ := if t = 0 then 1 else t^x

def covarianceFactor (Λ : ParameterMatrix) (x : ℝ) :=
  jointMoment Λ x (geometricRatio (conditionalRatio Λ) x)

theorem geometricRatio_spec {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x) :
    0 < geometricRatio t x ∧ geometricRatio t x ≤ 1 ∧ t^x ≤ geometricRatio t x := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,geometricRatio,if_pos rfl,Real.zero_rpow hx.ne']
    norm_num
  rw [geometricRatio,if_neg he.ne']
  exact ⟨Real.rpow_pos_of_pos he _,(Real.rpow_lt_one ht ht' hx).le,le_rfl⟩

def CovarianceTest (n : ℕ) (η R δ : ℝ) (G : Set ParameterMatrix) : Prop :=
  ∀ Λ ∈ truncatedDomain η, Λ ∈ G → ∃ x : ℝ, 0 < x ∧ x < 1 ∧
    R^(-x) * (covarianceFactor Λ x)^n ≤ δ

theorem CovarianceTest.check {n : ℕ} {η R δ : ℝ} {G : Set ParameterMatrix}
    (h : CovarianceTest n η R δ G) : FilterTest n η R δ G := by
  intro Λ hΛ hG hn hp hR
  obtain ⟨x,hx,hx',he⟩ := h Λ hΛ hG
  obtain ⟨hr,hr',ht⟩ := geometricRatio_spec (conditionalRatio_nonneg Λ hp)
    (conditionalRatio_lt_one Λ hp) hx
  exact (joint_filter_cost hp hn _ hR hx.le hx' hr hr' ht).trans (ENNReal.ofReal_le_ofReal he)
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}

variable (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]

/-- Finite-block, joint-key, prepare-and-measure security for arbitrary
block channels. The covariance and disk tests are scalar inequalities, with
no hypotheses on the attack's measured statistics or acceptance rate. -/
theorem Tests.covariance_security [Nonempty Key] (D : Code n m t q) (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hcost : CovarianceTest n η R δ (P.removed u v)ᶜ)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) -
      Real.logb 2 (comparisonFactor n K η R (samplingMap C M)) -
      (t : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    DiscreteSecurity C N D P.score w hw tag p h
      (((2 : ℝ)^r)⁻¹ + P.loss K η u v δ + ε/2) := by
  let : Nontrivial E := eve_nontrivial C N
  exact security_of_jointError C N D P.score w hw tag p hp h
    (P.filter_security N D hn h0 h1 herr u v hR hd hcost.check w hw tag hv p hp h hh
      (fun _ : Unit => 0) ell r hkey htag hε hlen)

end CVQKD.Discrete
