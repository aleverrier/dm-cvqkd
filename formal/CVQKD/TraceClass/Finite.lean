import CVQKD.TraceClass.Sandwich
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positiveTrace_rankOne (x : H) :
    positiveOperatorTrace (rankOne ℂ x x) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [positiveOperatorTrace_eq_basis (chosenBasis H) (isPositive_rankOne_self x)]
  convert hilbertBasis_tsum_norm_sq (chosenBasis H) x using 1
  apply tsum_congr
  intro i
  rw [inner_right_rankOne_apply, ← inner_conj_symm x (chosenBasis H i),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem rankOne_self_mem (x : H) : rankOne ℂ x x ∈ operators H :=
  Submodule.subset_span ⟨isPositive_rankOne_self x, by rw [positiveTrace_rankOne]; exact ENNReal.ofReal_ne_top⟩

theorem rankOne_mem (x y : H) : rankOne ℂ x y ∈ operators H := by
  have h := cross_mem (toSpanSingleton ℂ x) (toSpanSingleton ℂ y)
    (rankOne_self_mem (1 : ℂ))
  convert h using 1
  ext z
  simp [adjoint_toSpanSingleton]

def rankOneTC (x y : H) : TC H := ⟨rankOne ℂ x y, rankOne_mem x y⟩

theorem trace_rankOneTC (x y : H) : trace (rankOneTC x y) = inner ℂ y x := by
  rw [trace_eq_basis (chosenBasis H)]
  simp only [traceIn, rankOneTC, inner_right_rankOne_apply]
  simpa [mul_comm] using (chosenBasis H).tsum_inner_mul_inner y x

/-- A positive bounded operator with zero established positive trace is zero. -/
theorem positiveTrace_eq_zero_iff {T : H →L[ℂ] H} (hT : T.IsPositive) :
    positiveOperatorTrace T = 0 ↔ T = 0 := by
  constructor
  · intro ht
    have hb : ∀ i, CFC.sqrt T (chosenBasis H i) = 0 := by
      have hz := (positiveOperatorTrace_eq_basis (chosenBasis H) hT).symm.trans ht
      simp_rw [positive_sqrt_diagonal hT] at hz
      intro i
      have hi := (ENNReal.tsum_eq_zero.mp hz) i
      have hnorm : ‖CFC.sqrt T (chosenBasis H i)‖ ^ 2 = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp hi) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hs : CFC.sqrt T = 0 := by
      ext x
      apply (chosenBasis H).repr.injective
      ext i
      simp only [HilbertBasis.repr_apply_apply, zero_apply, map_zero]
      calc
        inner ℂ (chosenBasis H i) (CFC.sqrt T x) =
            inner ℂ (CFC.sqrt T (chosenBasis H i)) x := by
          rw [← adjoint_inner_right, positive_sqrt_adjoint hT]
        _ = 0 := by rw [hb, inner_zero_left]
    have hsq := CFC.sqrt_mul_sqrt_self T ((nonneg_iff_isPositive T).mpr hT)
    simpa [hs] using hsq.symm
  · rintro rfl
    rw [positiveOperatorTrace_eq_basis (chosenBasis H) isPositive_zero]
    simp

theorem trace_zero_positive_iff (T : TC H) (hT : T.val.IsPositive) :
    trace T = 0 ↔ T.val = 0 := by
  rw [trace_positive T hT, Complex.ofReal_eq_zero]
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left ((positive_mem_iff hT).mp T.property),
    positiveTrace_eq_zero_iff hT]

theorem finite_operator_mem [FiniteDimensional ℂ H] (T : H →L[ℂ] H) : T ∈ operators H := by
  let b := stdOrthonormalBasis ℂ H
  have he : T = ∑ i, rankOne ℂ (T (b i)) (b i) := by
    ext x
    calc
      T x = T (∑ i, inner ℂ (b i) x • b i) := congrArg T (b.sum_repr' x).symm
      _ = _ := by simp [map_sum]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => rankOne_mem _ _

def ofFinite [FiniteDimensional ℂ H] (T : H →L[ℂ] H) : TC H := ⟨T, finite_operator_mem T⟩

theorem trace_eq_finite [FiniteDimensional ℂ H] (T : TC H) :
    trace T = LinearMap.trace ℂ H T.val.toLinearMap := by
  rw [trace_eq_basis (stdOrthonormalBasis ℂ H).toHilbertBasis]
  simp only [traceIn, tsum_fintype, OrthonormalBasis.coe_toHilbertBasis]
  exact (LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H)).symm

end CVQKD.TraceClass
