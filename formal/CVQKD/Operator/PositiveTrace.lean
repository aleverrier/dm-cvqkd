import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
open scoped BigOperators ENNReal
namespace CVQKD.Operator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The standard extended positive trace, defined without choosing a Hilbert basis.
For positive operators it is the supremum of all finite orthonormal diagonal sums. -/
def positiveOperatorTrace (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (v : Fin m → H) (_ : Orthonormal ℂ v),
    ∑ i, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re

theorem finite_orthonormal_diagonal_le_trace (T : H →L[ℂ] H) {m : ℕ}
    (v : Fin m → H) (hv : Orthonormal ℂ v) :
    (∑ i, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re) ≤ positiveOperatorTrace T :=
  le_iSup_of_le m (le_iSup_of_le v (le_iSup_of_le hv le_rfl))

theorem positiveOperatorTrace_le {T : H →L[ℂ] H} {c : ℝ≥0∞}
    (h : ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℂ v →
      (∑ i, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re) ≤ c) :
    positiveOperatorTrace T ≤ c := by
  exact iSup_le fun m => iSup_le fun v => iSup_le fun hv => h m v hv

theorem orthonormal_finset_diagonal_le_trace {ι : Type*}
    (T : H →L[ℂ] H) (v : ι → H) (hv : Orthonormal ℂ v) (s : Finset ι) :
    (∑ i ∈ s, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re) ≤ positiveOperatorTrace T := by
  classical
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  have hw : Orthonormal ℂ (fun i => v (e i)) :=
    hv.comp (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  have h := finite_orthonormal_diagonal_le_trace T (fun i => v (e i)) hw
  convert h using 1
  rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]

theorem orthonormal_tsum_diagonal_le_trace {ι : Type*}
    (T : H →L[ℂ] H) (v : ι → H) (hv : Orthonormal ℂ v) :
    (∑' i, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re) ≤ positiveOperatorTrace T := by
  exact ENNReal.summable.tsum_le_of_sum_le fun s => orthonormal_finset_diagonal_le_trace T v hv s

end CVQKD.Operator
