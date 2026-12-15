import CVQKD.Discrete.Radial.Grading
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

def damping (n q : ℕ) := ((1:ℝ)/2)^q / (1 + ‖raisedGrade n q‖)

theorem damping_pos (n q : ℕ) : 0 < damping n q := by unfold damping; positivity

/-- Bounded version of invariant pair multiplication. Only the polar
factor will be used. The attenuation can be chosen independently per degree. -/
def dampedRaise (n : ℕ) := ∑' q, (damping n q:ℂ) • raisedGrade n q

theorem dampedRaise_sum (n : ℕ) :
    HasSum (fun q => (damping n q:ℂ) • raisedGrade n q) (dampedRaise n) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
  intro q
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (damping_pos n q),damping,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem dampedRaise_apply (n : ℕ) (x : Space (ABModes n)) :
    HasSum (fun q => (damping n q:ℂ) • raisedGrade n q x) (dampedRaise n x) := by
  have he := (ContinuousLinearMap.apply ℂ (Space (ABModes n)) x).hasSum (dampedRaise_sum n)
  simp only [ContinuousLinearMap.apply_apply,smul_apply] at he
  exact he

theorem dampedRaise_intertwines (n : ℕ) (A B : Space (ABModes n) →L[ℂ] Space (ABModes n))
    (h : ∀ q x, raisedGrade n q (A x) = B (raisedGrade n q x)) :
    dampedRaise n ∘L A = B ∘L dampedRaise n := by
  ext x : 1
  apply (dampedRaise_apply n (A x)).unique
  exact (B.hasSum (dampedRaise_apply n x)).congr_fun fun q => by rw [map_smul,h]

theorem dampedRaise_degree (n q : ℕ) (x : Space (ABModes n)) :
    photons (ABModes n) (· = q+2) (dampedRaise n x) =
      (damping n q:ℂ) • raisedGrade n q x := by
  have hs := (photons (ABModes n) (· = q+2)).hasSum (dampedRaise_apply n x)
  rw [← hs.tsum_eq,tsum_eq_single q]
  · rw [map_smul,raisedGrade_out,if_pos rfl]
  · intro j hj
    rw [map_smul,raisedGrade_out, if_neg (by omega : j+2 ≠ q+2),smul_zero]

theorem dampedRaise_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (dampedRaise n) := by
  change Function.Injective (dampedRaise n).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change dampedRaise n x = 0 at hx
  apply lp.ext
  funext d
  have hz := dampedRaise_degree n d.degree x
  rw [hx,map_zero] at hz
  have hh := raisedGrade_null n hn d.degree x
    ((smul_eq_zero.mp hz.symm).resolve_left (Complex.ofReal_ne_zero.mpr (damping_pos _ _).ne'))
  have hh' := congrArg (fun z : Space (ABModes n) => z d) hh
  simpa only [photons,occupationProjection_apply,if_true] using hh'

end CVQKD.Discrete
