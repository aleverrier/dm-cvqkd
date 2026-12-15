import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

/-! Literal scalar confidence region and its topology. There is no law or
independence assumption and no actual-component model in this module. -/
noncomputable section
open MeasureTheory Set
namespace CVQKD.Parallel.Probability

/-- X, Y, X+Y, X-Y, X+iY, X-iY, respectively. -/
def sixForm (j : Fin 6) (e : Fin 4 → ℝ) : ℝ :=
  ![e 0, e 1, e 0 + e 1 + 2 * e 2, e 0 + e 1 - 2 * e 2,
    e 0 + e 1 - 2 * e 3, e 0 + e 1 + 2 * e 3] j

def kappaMinus (n : ℕ) (u : ℝ) : ℝ := 1 - Real.sqrt (2 * u / (n : ℝ))
def kappaPlus (n : ℕ) (u : ℝ) : ℝ :=
  1 + Real.sqrt (2 * u / (n : ℝ)) + u / (n : ℝ)

/-- The full physical family, including pure boundaries. -/
def physicalParameters : Set (Fin 4 → ℝ) :=
  {g | 1 ≤ g 0 ∧ 1 ≤ g 1 ∧
    4 * (g 2 ^ 2 + g 3 ^ 2) ≤
      (2 * g 0 - 1) * (2 * g 1 - 1) - 1 - |2 * g 0 - 2 * g 1|}

/-- Closed simultaneous bands with the exact manuscript constants. -/
def confidenceBands (n : ℕ) (u : ℝ) (g e : Fin 4 → ℝ) : Prop :=
  ∀ j : Fin 6, kappaMinus n u * sixForm j g ≤ sixForm j e ∧
    sixForm j e ≤ kappaPlus n u * sixForm j g

/-- The fixed rectangle is literal coordinatewise Icc; no physical information
is imposed on the empirical witness beyond the six displayed inequalities. -/
def confidenceSet (n : ℕ) (u : ℝ) (lo hi : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {g | g ∈ physicalParameters ∧ ∃ e ∈ Set.Icc lo hi, confidenceBands n u g e}

@[simp] theorem sixForm_zero (e : Fin 4 → ℝ) : sixForm 0 e = e 0 := rfl
@[simp] theorem sixForm_one (e : Fin 4 → ℝ) : sixForm 1 e = e 1 := rfl

theorem continuous_sixForm (j : Fin 6) : Continuous (sixForm j) := by
  fin_cases j <;> unfold sixForm <;> fun_prop

theorem kappaMinus_pos (n : ℕ) {u : ℝ} (hu : 0 < u) (hun : u < (n : ℝ) / 2) :
    0 < kappaMinus n u := by
  have hn : 0 < (n : ℝ) := by linarith
  have hq : 2 * u / (n : ℝ) < 1 := (div_lt_one hn).mpr (by linarith)
  have hs : Real.sqrt (2 * u / (n : ℝ)) < 1 := by
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq)
  exact sub_pos.mpr hs

/-- Physicality is a closed finite set of scalar inequalities. -/
theorem isClosed_physicalParameters : IsClosed physicalParameters := by
  have h0 : IsClosed {g : Fin 4 → ℝ | 1 ≤ g 0} := isClosed_le continuous_const (by fun_prop)
  have h1 : IsClosed {g : Fin 4 → ℝ | 1 ≤ g 1} := isClosed_le continuous_const (by fun_prop)
  have hc : IsClosed {g : Fin 4 → ℝ | 4 * (g 2 ^ 2 + g 3 ^ 2) ≤
      (2 * g 0 - 1) * (2 * g 1 - 1) - 1 - |2 * g 0 - 2 * g 1|} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h0.inter (h1.inter hc)

/-- Compactness of the witness rectangle makes its existential projection
closed. No positivity assumptions on the confidence widths are needed here. -/
theorem isClosed_confidenceSet (n : ℕ) (u : ℝ) (lo hi : Fin 4 → ℝ) :
    IsClosed (confidenceSet n u lo hi) := by
  let E := Set.Icc lo hi
  let : CompactSpace E := isCompact_iff_compactSpace.mp isCompact_Icc
  let T : Set ((Fin 4 → ℝ) × E) :=
    {p | confidenceBands n u p.1 p.2.val}
  have hT : IsClosed T := by
    simp only [T, confidenceBands, Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    have hg : Continuous (fun p : (Fin 4 → ℝ) × E => sixForm j p.1) :=
      (continuous_sixForm j).comp continuous_fst
    have he : Continuous (fun p : (Fin 4 → ℝ) × E => sixForm j p.2.val) :=
      (continuous_sixForm j).comp (continuous_subtype_val.comp continuous_snd)
    exact (isClosed_le (hg.const_mul _) he).inter (isClosed_le he (hg.const_mul _))
  have heq : confidenceSet n u lo hi = physicalParameters ∩ Prod.fst '' T := by
    ext g
    constructor
    · rintro ⟨hg, e, he, hb⟩
      exact ⟨hg, (g, ⟨e, he⟩), hb, rfl⟩
    · rintro ⟨hg, ⟨g', e⟩, hb, hEq⟩
      change g' = g at hEq
      subst g'
      exact ⟨hg, e.val, e.property, hb⟩
  rw [heq]
  exact isClosed_physicalParameters.inter (isClosedMap_fst_of_compactSpace T hT)

/-- The first two bands supply literal upper bounds for both variances. -/
theorem confidenceSet_variance_bounds (n : ℕ) (u : ℝ) (lo hi g : Fin 4 → ℝ)
    (hk : 0 < kappaMinus n u) (hg : g ∈ confidenceSet n u lo hi) :
    g 0 ≤ hi 0 / kappaMinus n u ∧ g 1 ≤ hi 1 / kappaMinus n u := by
  rcases hg with ⟨_, e, he, hb⟩
  constructor
  · apply (le_div_iff₀ hk).mpr
    have hh := (hb 0).1.trans (he.2 0)
    simpa only [sixForm_zero, mul_comm] using hh
  · apply (le_div_iff₀ hk).mpr
    have hh := (hb 1).1.trans (he.2 1)
    simpa only [sixForm_one, mul_comm] using hh

/-- A finite coordinatewise enclosure, used only to prove compactness.
It does not replace the existential confidence-set definition. -/
theorem confidenceSet_subset_box (n : ℕ) (u : ℝ) (lo hi : Fin 4 → ℝ)
    (hk : 0 < kappaMinus n u) (hA : 0 < hi 0) (hB : 0 < hi 1) :
    confidenceSet n u lo hi ⊆
      Set.Icc (fun _ => -(hi 0 / kappaMinus n u + hi 1 / kappaMinus n u + 1))
        (fun _ => hi 0 / kappaMinus n u + hi 1 / kappaMinus n u + 1) := by
  intro g hg
  let A := hi 0 / kappaMinus n u
  let B := hi 1 / kappaMinus n u
  have hAp : 0 < A := div_pos hA hk
  have hBp : 0 < B := div_pos hB hk
  have hab := confidenceSet_variance_bounds n u lo hi g hk hg
  have ha : g 0 ≤ A := hab.1
  have hb : g 1 ≤ B := hab.2
  rcases hg.1 with ⟨ha1, hb1, hc⟩
  have ha0 : 0 ≤ g 0 := by linarith
  have hb0 : 0 ≤ g 1 := by linarith
  have hc0 : g 2 ^ 2 + g 3 ^ 2 ≤ g 0 * g 1 := by
    nlinarith [abs_nonneg (2 * g 0 - 2 * g 1)]
  have hp : g 0 * g 1 ≤ A * B := mul_le_mul ha hb hb0 hAp.le
  have hr : g 2 ^ 2 ≤ A * B := by nlinarith [sq_nonneg (g 3)]
  have hi' : g 3 ^ 2 ≤ A * B := by nlinarith [sq_nonneg (g 2)]
  have hAB : 0 ≤ A * B := mul_nonneg hAp.le hBp.le
  have hs : A * B < (A + B + 1) ^ 2 := by nlinarith [sq_nonneg A, sq_nonneg B]
  have hrB := abs_le_of_sq_le_sq' (hr.trans hs.le) (by linarith : 0 ≤ A + B + 1)
  have hiB := abs_le_of_sq_le_sq' (hi'.trans hs.le) (by linarith : 0 ≤ A + B + 1)
  change (∀ j, -(A + B + 1) ≤ g j) ∧ (∀ j, g j ≤ A + B + 1)
  constructor
  · intro j
    fin_cases j
    · change -(A + B + 1) ≤ g 0
      linarith
    · change -(A + B + 1) ≤ g 1
      linarith
    · exact hrB.1
    · exact hiB.1
  · intro j
    fin_cases j
    · change g 0 ≤ A + B + 1
      linarith
    · change g 1 ≤ A + B + 1
      linarith
    · exact hrB.2
    · exact hiB.2

/-- The manuscript confidence set is compact for the exact allowed range of u.
The result includes an empty rectangle or an empty physical intersection. -/
theorem isCompact_confidenceSet (n : ℕ) {u : ℝ} (hu : 0 < u)
    (hun : u < (n : ℝ) / 2) (lo hi : Fin 4 → ℝ)
    (hA : 0 < hi 0) (hB : 0 < hi 1) :
    IsCompact (confidenceSet n u lo hi) := by
  exact isCompact_Icc.of_isClosed_subset (isClosed_confidenceSet n u lo hi)
    (confidenceSet_subset_box n u lo hi (kappaMinus_pos n hu hun) hA hB)

theorem measurableSet_confidenceSet (n : ℕ) (u : ℝ) (lo hi : Fin 4 → ℝ) :
    MeasurableSet (confidenceSet n u lo hi) :=
  (isClosed_confidenceSet n u lo hi).measurableSet


end CVQKD.Parallel.Probability
