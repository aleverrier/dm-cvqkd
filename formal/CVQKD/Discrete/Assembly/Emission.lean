import CVQKD.Discrete.Moment.Formula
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

variable (D : Instrument H J E)

/-- The post-instrument density with internal flags summed. -/
def Instrument.emit (v : J → H) := ∑ j, diagonalBlock j (D.apply (rankOneHermitian (v j)))

theorem Instrument.emit_positive (v : J → H) : Positive (D.emit v) :=
  positive_finite_sum _ (fun j => diagonalBlock_positive j
    (D.apply_positive (rankOneHermitian_positive (v j))))

theorem Instrument.emit_zero : D.emit (fun _ => 0) = 0 := by
  have hh : rankOneHermitian (0:H) = 0 := norm_eq_zero.mp (by simp)
  simp [Instrument.emit,hh]

theorem Instrument.emit_scale (a : ℂ) (v : J → H) :
    D.emit (fun j => a • v j) = ‖a‖^2 • D.emit v := by
  simp only [Instrument.emit,rankOneHermitian_smul_complex,map_smul,Finset.smul_sum]

theorem Instrument.roots : ∃ W : J → H →L[ℂ] H,
    (∀ v, realTrace (D.emit v) = ∑ j, ‖W j (v j)‖^2) ∧
    (∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) := by
  obtain ⟨W,hw,hi⟩ := branch_roots D.map D.pos D.tr
  refine ⟨W,fun v => ?_,hi⟩
  simp only [Instrument.emit,map_sum,hw]
  rfl

/-- Scalarize the actual map at a unit output vector, independently of
the effect used to integrate the total trace. -/
theorem Instrument.diagonal_roots {x : E} (hx : ‖x‖ = 1) :
    ∃ W : J → H →L[ℂ] H, ∀ v, (inner ℂ x (operator (D.emit v) x)).re =
      ∑ j, ‖W j (v j)‖^2 := by
  let φ (j : J) : TC H →ₗ[ℂ] ℂ :=
    { toFun := fun t => inner ℂ x ((block (D.map t) j j).val x)
      map_add' := by
        intro a b
        rw [map_add]
        change inner ℂ x (((crossMap (coord j) (coord j)) (D.map a + D.map b)).val x) = _
        rw [map_add]
        exact inner_add_right _ _ _
      map_smul' := by
        intro a b
        rw [map_smul]
        change inner ℂ x (((crossMap (coord j) (coord j)) (a • D.map b)).val x) = _
        rw [map_smul]
        exact inner_smul_right _ _ _ }
  have ex (j : J) : ∃ W : H →L[ℂ] H, ∀ z, ‖W z‖ ^ 2 = (φ j (rankOneTC z z)).re := by
    refine exists_branch_root (φ j) (fun z => ?_) (fun z => ?_) (fun z => ?_)
    · exact congrArg Complex.im (positive_diagonal_real (branchState_positive D.map D.pos j z) x)
    · exact positive_diagonal_nonneg (branchState_positive D.map D.pos j z) _
    · have hp (i : J) := diagonalBlock_positive i (D.apply_positive (rankOneHermitian_positive z))
      refine (Positive.unit_diagonal_le (hp j) hx).trans ?_
      apply le_trans _ (branchState_sum D.map D.tr z).le
      exact Finset.single_le_sum (f := fun i => (trace (branchState D.map i z)).re)
        (fun i _ => (hp i).trace_nonneg) (Finset.mem_univ j)
  choose W hw using ex
  refine ⟨W,fun v => ?_⟩
  simp only [Instrument.emit,map_sum,sum_apply,inner_sum,Complex.re_sum,hw]
  rfl

end CVQKD.Discrete
