import CVQKD.Discrete.Assembly.Emission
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

/-- Use a fixed basis on the domain and a fixed basis on the copy.
Neither is required to diagonalize a state. -/
theorem frame_mass (d : HilbertBasis I ℂ (Space (Fin n))) (L : Levels m →L[ℂ] Levels m)
    (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n)) (A : Space (Fin n) →L[ℂ] H) :
    (∑ r : Words n m, mass (A (star (U (aliceSample L r))))) ≤
      ENNReal.ofReal ((‖L‖^2)^n) * ∑' i, mass (A (d i)) := by
  let b := chosenBasis H
  let v (r : Words n m) := A (star (U (aliceSample L r)))
  have he (r : Words n m) : mass (v r) =
      ∑' k, ENNReal.ofReal (‖inner ℂ (v r) (b k)‖^2) := by
    rw [mass,hilbertBasis_norm_sq_ofReal b]
    exact tsum_congr fun k => by rw [norm_inner_symm]
  change ∑ r, mass (v r) ≤ _ * ∑' i, ENNReal.ofReal (‖A (d i)‖^2)
  rw [← tsum_fintype (L := SummationFilter.unconditional _),hs_flip b d A,← ENNReal.tsum_mul_left]
  simp_rw [he]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (rotated_frame L U A (b k))

omit [CompleteSpace H] in
theorem sum_mass (W : J → H →L[ℂ] H) (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) (z : H) :
    ∑ j, mass (W j z) = mass z := by
  simp only [mass,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),hw]


theorem sum_lower (p : J → X → ℝ≥0∞) :
    ∑ j, (∫⁻ y, p j y ∂μ) ≤ ∫⁻ y, ∑ j, p j y ∂μ := by
  suffices hh : ∀ s : Finset J, ∑ j ∈ s, (∫⁻ y, p j y ∂μ) ≤ ∫⁻ y, ∑ j ∈ s, p j y ∂μ from
    hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

omit [CompleteSpace H] in
theorem split_mass (d : I → H) (W : J → H →L[ℂ] H)
    (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) :
    ∑ j, (∑' i, mass (W j (d i))) = ∑' i, mass (d i) := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _),ENNReal.tsum_comm]
  exact tsum_congr fun _ => by rw [tsum_fintype,sum_mass W hw]

end CVQKD.Discrete
