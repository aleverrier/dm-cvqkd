import CVQKD.Purification.CutoffAction
import CVQKD.Purification.FiniteTwirl
import CVQKD.Invariant.ModeRegrouping

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant Matrix

abbrev ABModes (n : ℕ) := Fin n × Fin 2
abbrev ABIndex (n K : ℕ) := CutoffIndex (ABModes n) K
abbrev ABFinite (n K : ℕ) := EuclideanSpace ℂ (ABIndex n K)

@[simp] theorem abMatrix_one (n : ℕ) : abMatrix n 1 = 1 := by
  ext ⟨s,i⟩ ⟨r,j⟩
  fin_cases i <;> fin_cases j <;> simp [abMatrix, Matrix.one_apply, Prod.mk.injEq]

theorem abMatrix_mul (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    abMatrix n (A * B) = abMatrix n A * abMatrix n B := by
  ext ⟨s,i⟩ ⟨r,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [abMatrix, Matrix.mul_apply, Fintype.sum_prod_type]

theorem abMatrix_star (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    abMatrix n Aᴴ = (abMatrix n A)ᴴ := by
  ext ⟨s,i⟩ ⟨r,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [abMatrix, Matrix.conjTranspose_apply, RCLike.star_def]

def abUnitary (n : ℕ) (U : ModeUnitary n) : Matrix.unitaryGroup (ABModes n) ℂ :=
  ⟨abMatrix n U.val, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (abMatrix n U.val)ᴴ * abMatrix n U.val = 1
    have hU : U.valᴴ * U.val = 1 := U.property.1
    rw [← abMatrix_star, ← abMatrix_mul, hU, abMatrix_one]⟩

def abRepresentation (n : ℕ) : ModeUnitary n →* Matrix.unitaryGroup (ABModes n) ℂ where
  toFun := abUnitary n
  map_one' := Subtype.ext (abMatrix_one n)
  map_mul' U V := Subtype.ext (abMatrix_mul n U.val V.val)

theorem continuous_abRepresentation (n : ℕ) : Continuous (abRepresentation n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  rintro ⟨s,i⟩
  apply continuous_pi
  rintro ⟨r,j⟩
  change Continuous (fun U : ModeUnitary n => abMatrix n U.val (s,i) (r,j))
  simp only [abMatrix]
  have hentry : Continuous (fun U : ModeUnitary n => U.val s r) :=
    (continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val)
  split_ifs
  · exact hentry
  · exact hentry.star
  · exact continuous_const

/-- The actual W_U=V_U on A and V_conjugate(U) on B, in occupation space. -/
def abAction (n : ℕ) (U : ModeUnitary n) : Space (ABModes n) ≃ₗᵢ[ℂ] Space (ABModes n) :=
  secondQuantizationEquiv (abUnitary n U)

/-- Restriction of the actual AB passive action, in the cutoff occupation basis. -/
def abCutoffRepresentation (n K : ℕ) : ModeUnitary n →* Matrix.unitaryGroup (ABIndex n K) ℂ :=
  (cutoffRepresentation (ABModes n) K).comp (abRepresentation n)

theorem continuous_abCutoffRepresentation (n K : ℕ) :
    Continuous (abCutoffRepresentation n K) :=
  (continuous_cutoffRepresentation (ABModes n) K).comp (continuous_abRepresentation n)

/-- Literal Haar twirl on the actual finite physical AB input. -/
def physicalTwirl (n K : ℕ) : Matrix (ABIndex n K) (ABIndex n K) ℂ →L[ℂ]
    Matrix (ABIndex n K) (ABIndex n K) ℂ :=
  haarTwirl (unitaryHaar (Fin n)) (abCutoffRepresentation n K)

theorem physicalTwirl_uniform_finite (n K : ℕ) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (U : Fin m → ModeUnitary n) (p : Fin m → ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      ∀ M : Matrix (ABIndex n K) (ABIndex n K) ℂ,
        physicalTwirl n K M = ∑ j, p j •
          ((abCutoffRepresentation n K (U j)).val * M *
            (abCutoffRepresentation n K (U j)).valᴴ) :=
  haarTwirl_uniform_finite _ _ (continuous_abCutoffRepresentation n K)

end CVQKD.Purification
