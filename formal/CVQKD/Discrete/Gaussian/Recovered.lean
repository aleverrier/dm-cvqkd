import CVQKD.Discrete.Gaussian.Sampled
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

open CVQKD.Invariant
variable {n m l : ℕ} {J H E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def Instrument.reference (D : Instrument H J E) (ρ : HermitianTC H) :=
  ∑ j, diagonalBlock j (D.apply ρ)

theorem Instrument.reference_positive (D : Instrument H J E) {ρ : HermitianTC H}
    (hp : Positive ρ) : Positive (D.reference ρ) :=
  positive_finite_sum _ (fun j => diagonalBlock_positive j (D.apply_positive hp))

theorem Instrument.reference_trace (D : Instrument H J E) (ρ : HermitianTC H) :
    realTrace (D.reference ρ) = realTrace ρ := by
  rw [Instrument.reference,map_sum,← realTrace_eq_sum_diagonalBlock]
  change (trace (toTC (liftPositive D.map D.pos ρ))).re = (trace (toTC ρ)).re
  rw [liftPositive_toTC,D.tr]

/-- Selection can depend on the honest word. Every branch may have a
different input field. The same instrument is used throughout. -/
theorem Instrument.word_bound (D : Instrument H J E)
    (w : J → Words n m → H) (p : Words n m → Prop) (ρ : HermitianTC H) (a : ℝ)
    (h : ∀ j, (∑ r, rankOne ℂ (w j r) (w j r)) ≤ a • operator ρ) :
    operator (∑ r, if p r then
      ∑ j, diagonalBlock j (D.apply (rankOneHermitian (w j r))) else 0) ≤
        a • operator (D.reference ρ) := by
  let f := fun j r => diagonalBlock j (D.apply (rankOneHermitian (w j r)))
  refine le_trans (b := operator (∑ r, ∑ j, f j r)) ?_ ?_
  · rw [map_sum,map_sum]
    apply Finset.sum_le_sum
    intro r _
    split
    · exact le_rfl
    · rw [map_zero,nonneg_iff_isPositive]
      exact positive_finite_sum _ (fun j => diagonalBlock_positive j
        (D.apply_positive (rankOneHermitian_positive _)))
  · rw [Finset.sum_comm,Instrument.reference,map_sum,map_sum,Finset.smul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hb : Positive (a • ρ - ∑ r, rankOneHermitian (w j r)) := by
      rw [← operator_le_iff_positive_sub,map_smul,map_sum]
      exact h j
    have hu := diagonalBlock_positive j (D.apply_positive hb)
    simp only [map_sub,map_sum,map_smul] at hu
    rw [← operator_le_iff_positive_sub,map_smul] at hu
    exact hu

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
  (hn : 0 < n) {R : ℝ} (hR : 0 < R)
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)

def filteredSample (y : Outcome n) (j : J) (r : Words n m) :=
  bobFilter hn hΛ hR (outcomeAction n (U j) y)
    (star (secondQuantizationEquiv (U j) (aliceSample L r)))

/-- Conditional operator bound for the actual correlated instrument,
with Bob's density factored out. No independence of flags is required. -/
theorem filtered_recovery (y : Outcome n) :
    let w := filteredSample hΛ hn hR L U y
    operator (∑ r, if y ∈ T.accepted r then
      ∑ j, diagonalBlock j (D.apply (rankOneHermitian (w j r))) else 0) ≤
      ((‖L‖^2)^n * (R/4)) • operator (D.reference (eveMarginal n Λ)) := by
  exact D.word_bound _ _ _ _ (fun j => filtered_frame hΛ hn hR L
    (secondQuantizationEquiv (U j)) (outcomeAction n (U j) y))

end CVQKD.Discrete
