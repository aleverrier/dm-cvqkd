import CVQKD.Discrete.Radial.Matrix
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

variable {K q : ℕ}

def radialContraction (S : H →L[ℂ] H) (g : Fin K × Fin q → ℂ) :=
  (radialSize g : ℂ)⁻¹ • radialMatrix S g

theorem radialContraction_spec (S : H →L[ℂ] H)
    (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H) (g : Fin K × Fin q → ℂ) :
    ‖radialContraction S g‖ ≤ 1 ∧
    (radialSize g : ℂ) • radialContraction S g = radialMatrix S g := by
  have he := radialMatrix_bound S hs g
  unfold radialContraction
  by_cases h : radialSize g = 0
  · rw [h] at he
    simp [norm_le_zero_iff.mp he]
  have hp := lt_of_le_of_ne (show 0 ≤ radialSize g from Real.sqrt_nonneg _) (Ne.symm h)
  constructor
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,← div_eq_inv_mul]
    exact (div_le_one hp).mpr he
  · exact smul_inv_smul₀ (by exact_mod_cast h : (radialSize g : ℂ) ≠ 0) _

theorem radialContraction_measurable (S : H →L[ℂ] H) (g : X → Fin K × Fin q → ℂ)
    (hg : ∀ i, AEStronglyMeasurable (fun x => g x i) μ) :
    AEStronglyMeasurable (fun x => radialContraction S (g x)) μ := by
  have h : AEStronglyMeasurable (fun x => (radialSize (g x) : ℂ)) μ := by
    exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hg i).norm.pow 2)
  exact h.aemeasurable.inv.aestronglyMeasurable.smul (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (hg i).smul aestronglyMeasurable_const)

end CVQKD.Discrete
