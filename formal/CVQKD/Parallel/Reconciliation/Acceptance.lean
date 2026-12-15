import CVQKD.Heterodyne.Covariance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic

/-! Deterministic certified-box geometry. This file proves the exact box
containment implication from the three reconstruction/norm bounds. The literal
quantised reconstruction is connected to these premises in Reconstruction.lean;
no Gaussian or decoder-independence premise enters the geometry. -/
noncomputable section
open scoped ComplexConjugate
open MeasureTheory
namespace CVQKD.Parallel.Reconciliation
open CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Invariant

abbrev GramPoint := Fin 4 → ℝ

/-- The manuscript's ordered statistics `(e_A,e_B,e_R,e_I)`, with `X†Y`. -/
def empiricalGram (n : ℕ) (X Y : Outcome n) : GramPoint :=
  ![‖X‖ ^ 2 / n, ‖Y‖ ^ 2 / n, (inner ℂ X Y).re / n, (inner ℂ X Y).im / n]

/-- Inclusive certified intervals, including the exact singleton Alice norm.
`bLo,bHi` are the unnormalised sums of announced squared radii. -/
def certifiedBox (n : ℕ) (X Yhat : Outcome n) (bLo bHi D : ℝ) : Set GramPoint :=
  {e | e 0 = ‖X‖ ^ 2 / n ∧
    bLo / n ≤ e 1 ∧ e 1 ≤ bHi / n ∧
    (inner ℂ X Yhat).re / n - ‖X‖ * D / n ≤ e 2 ∧
    e 2 ≤ (inner ℂ X Yhat).re / n + ‖X‖ * D / n ∧
    (inner ℂ X Yhat).im / n - ‖X‖ * D / n ≤ e 3 ∧
    e 3 ≤ (inner ℂ X Yhat).im / n + ‖X‖ * D / n}

/-- The invariant virtual event, without changing its boundary. -/
def virtualGramEvent (n : ℕ) (E : Set GramPoint) : Set (Outcome n × Outcome n) :=
  {p | empiricalGram n p.1 p.2 ∈ E}

/-- Genuine complex correlation error; no stochastic quantisation model. -/
theorem correlation_error {n : ℕ} (X Y Yhat : Outcome n) {D : ℝ}
    (hD : ‖Y - Yhat‖ ≤ D) :
    ‖inner ℂ X (Y - Yhat)‖ ≤ ‖X‖ * D := by
  exact (norm_inner_le_norm X (Y - Yhat)).trans
    (mul_le_mul_of_nonneg_left hD (norm_nonneg X))

theorem correlation_re_error {n : ℕ} (X Y Yhat : Outcome n) {D : ℝ}
    (hD : ‖Y - Yhat‖ ≤ D) :
    |(inner ℂ X Y).re - (inner ℂ X Yhat).re| ≤ ‖X‖ * D := by
  have h := (Complex.abs_re_le_norm (inner ℂ X (Y - Yhat))).trans
    (correlation_error X Y Yhat hD)
  simpa only [inner_sub_right, Complex.sub_re] using h

theorem correlation_im_error {n : ℕ} (X Y Yhat : Outcome n) {D : ℝ}
    (hD : ‖Y - Yhat‖ ≤ D) :
    |(inner ℂ X Y).im - (inner ℂ X Yhat).im| ≤ ‖X‖ * D := by
  have h := (Complex.abs_im_le_norm (inner ℂ X (Y - Yhat))).trans
    (correlation_error X Y Yhat hD)
  simpa only [inner_sub_right, Complex.sub_im] using h

/-- Exact deterministic bridge from the reconstruction and norm bounds to
membership in Alice's entire certified box, including its endpoints. -/
theorem empiricalGram_mem_certifiedBox {n : ℕ} (hn : 0 < n)
    (X Y Yhat : Outcome n) {bLo bHi D : ℝ}
    (hLo : bLo ≤ ‖Y‖ ^ 2) (hHi : ‖Y‖ ^ 2 ≤ bHi)
    (hD : ‖Y - Yhat‖ ≤ D) :
    empiricalGram n X Y ∈ certifiedBox n X Yhat bLo bHi D := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := abs_le.mp (correlation_re_error X Y Yhat hD)
  have hi := abs_le.mp (correlation_im_error X Y Yhat hD)
  change _ = _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  refine ⟨rfl, div_le_div_of_nonneg_right hLo hnR.le,
    div_le_div_of_nonneg_right hHi hnR.le, ?_, ?_, ?_, ?_⟩
  · rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    linarith [hr.1]
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    linarith [hr.2]
  · rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    linarith [hi.1]
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    linarith [hi.2]

/-- Acceptance of the whole certified box implies the virtual Gram event.
The hypotheses are deterministic inequalities, not independence assumptions. -/
theorem certifiedBox_acceptance_implies_virtual {n : ℕ} (hn : 0 < n)
    (X Y Yhat : Outcome n) {bLo bHi D : ℝ} {E : Set GramPoint}
    (hLo : bLo ≤ ‖Y‖ ^ 2) (hHi : ‖Y‖ ^ 2 ≤ bHi)
    (hD : ‖Y - Yhat‖ ≤ D)
    (hAccept : certifiedBox n X Yhat bLo bHi D ⊆ E) :
    (X,Y) ∈ virtualGramEvent n E :=
  hAccept (empiricalGram_mem_certifiedBox hn X Y Yhat hLo hHi hD)

/-- The comparison event uses the same simultaneous mode unitary on X and Y. -/
theorem empiricalGram_unitary (n : ℕ) (U : ModeUnitary n) (X Y : Outcome n) :
    empiricalGram n (outcomeAction n U X) (outcomeAction n U Y) = empiricalGram n X Y := by
  simp only [empiricalGram, (outcomeAction n U).norm_map,
    (outcomeAction n U).inner_map_map]

theorem virtualGramEvent_invariant (n : ℕ) (E : Set GramPoint)
    (U : ModeUnitary n) (X Y : Outcome n) :
    (outcomeAction n U X, outcomeAction n U Y) ∈ virtualGramEvent n E ↔
      (X,Y) ∈ virtualGramEvent n E := by
  simp only [virtualGramEvent, Set.mem_ofPred_eq, empiricalGram_unitary]

end CVQKD.Parallel.Reconciliation
