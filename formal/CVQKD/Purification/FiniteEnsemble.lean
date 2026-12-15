import CVQKD.Purification.ABAction

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.Invariant Matrix

/-- One exact ensemble chosen for the finite physical channel, before any
input state or adversarial output Hilbert space is supplied. -/
structure PhysicalEnsemble (n K : ℕ) where
  size : ℕ
  size_pos : 0 < size
  unitary : Fin size → ModeUnitary n
  weight : Fin size → ℝ
  weight_nonneg : ∀ j, 0 ≤ weight j
  weight_sum : ∑ j, weight j = 1
  channel_identity : ∀ M : Matrix (ABIndex n K) (ABIndex n K) ℂ,
    physicalTwirl n K M = ∑ j, weight j •
      ((abCutoffRepresentation n K (unitary j)).val * M *
        (abCutoffRepresentation n K (unitary j)).valᴴ)

theorem physicalEnsemble_exists (n K : ℕ) : Nonempty (PhysicalEnsemble n K) := by
  obtain ⟨m, hm, U, p, hp, hp1, h⟩ := physicalTwirl_uniform_finite n K
  exact ⟨⟨m, hm, U, p, hp, hp1, h⟩⟩

def fixedEnsemble (n K : ℕ) : PhysicalEnsemble n K := Classical.choice (physicalEnsemble_exists n K)

abbrev Flag (n K : ℕ) := Fin (fixedEnsemble n K).size

def fallbackFlag (n K : ℕ) : Flag n K := ⟨0, (fixedEnsemble n K).size_pos⟩

instance flag_nonempty (n K : ℕ) : Nonempty (Flag n K) := ⟨fallbackFlag n K⟩

def ensembleMatrix (n K : ℕ) (j : Flag n K) : Matrix (ABIndex n K) (ABIndex n K) ℂ :=
  (abCutoffRepresentation n K ((fixedEnsemble n K).unitary j)).val

theorem fixedEnsemble_channel (n K : ℕ) (M : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    physicalTwirl n K M = ∑ j : Flag n K, ((fixedEnsemble n K).weight j : ℂ) •
      (ensembleMatrix n K j * M * (ensembleMatrix n K j)ᴴ) := by
  simpa only [Complex.coe_smul, ensembleMatrix] using (fixedEnsemble n K).channel_identity M

end CVQKD.Purification
