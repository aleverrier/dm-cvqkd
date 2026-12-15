import CVQKD.Components.FiniteCopyCoordinates
import CVQKD.TraceClass.PositiveSpectralSupport

/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem occupationEntry_hasSum {I M : Type*} [DecidableEq M]
    {v : I → Space M} {T : HermitianTC (Space M)}
    (hs : HasSum (fun i => rankOneHermitian (v i)) T) (a b : Occupation M) :
    HasSum (fun i => conj (v i b) * v i a) (operator T (occupationKet b) a) := by
  have h := (lp.evalCLM ℂ (fun _ : Occupation M => ℂ) 2 a).hasSum
    ((ContinuousLinearMap.apply ℂ (Space M) (occupationKet b)).hasSum (operatorCLM.hasSum hs))
  change HasSum (fun i => operator (rankOneHermitian (v i)) (occupationKet b) a)
    (operator T (occupationKet b) a) at h
  have he (i : I) : operator (rankOneHermitian (v i)) (occupationKet b) a =
      conj (v i b) * v i a := by
    rw [rankOneHermitian_operator, InnerProductSpace.rankOne_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← inner_conj_symm (v i) (occupationKet b), occupationKet_inner_vector]
  simpa only [he] using h

theorem hermitian_eq_of_occupationEntries {M : Type*} [DecidableEq M]
    {T U : HermitianTC (Space M)}
    (h : ∀ a b : Occupation M, operator T (occupationKet b) a = operator U (occupationKet b) a) :
    T = U := by
  have hk (b : Occupation M) : operator T (occupationKet b) = operator U (occupationKet b) := by
    apply lp.ext
    funext a
    exact h a b
  apply operator_injective
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext a
  calc
    operator T v a = inner ℂ (occupationKet a) (operator T v) :=
      (occupationKet_inner_vector a (operator T v)).symm
    _ = inner ℂ (operator T (occupationKet a)) v := by
      simpa only [operator_adjoint] using
        (ContinuousLinearMap.adjoint_inner_left (operator T) v (occupationKet a)).symm
    _ = inner ℂ (operator U (occupationKet a)) v := by rw [hk]
    _ = inner ℂ (occupationKet a) (operator U v) := by
      simpa only [operator_adjoint] using
        (ContinuousLinearMap.adjoint_inner_left (operator U) v (occupationKet a))
    _ = operator U v a := occupationKet_inner_vector a (operator U v)

variable {J : Type*} [Countable J]
local instance : MeasurableSpace J := ⊤

def productEveColumn (n : ℕ) (v : Fin n → J → CanonicalCopy 1) (k : Fin n → J) :
    CanonicalCopy n := copyProduct n (fun i => v i (k i))

omit [Countable J] in
theorem productEveColumn_norm_sq (n : ℕ) (v : Fin n → J → CanonicalCopy 1) (k : Fin n → J) :
    ‖productEveColumn n v k‖ ^ 2 = ∏ i, ‖v i (k i)‖ ^ 2 := copyProduct_norm_sq n _

omit [Countable J] in
theorem productEveColumn_norm_hasSum (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (hs : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1) :
    HasSum (fun k => ‖productEveColumn n v k‖ ^ 2) 1 := by
  simp only [productEveColumn_norm_sq]
  simpa only [Finset.prod_const_one] using finiteProduct_hasSum_nonneg n
    (fun i k => ‖v i k‖ ^ 2) (fun _ => 1) (fun _ _ => sq_nonneg _) hs

theorem productEveColumn_integrable (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (hs : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1) :
    Integrable (fun k => rankOneHermitian (productEveColumn n v k)) Measure.count := by
  apply integrable_count_iff.mpr
  simpa only [rankOneHermitian_norm] using (productEveColumn_norm_hasSum n v hs).summable

def productColumnOperator (n : ℕ) (v : Fin n → J → CanonicalCopy 1) : HermitianTC (CanonicalCopy n) :=
  densityIntegral (fun k => rankOneHermitian (productEveColumn n v k)) Measure.count

theorem productColumnOperator_hasSum (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (hs : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1) :
    HasSum (fun k => rankOneHermitian (productEveColumn n v k)) (productColumnOperator n v) :=
  densityIntegral_count_hasSum (productEveColumn_integrable n v hs) (fun _ => rankOneHermitian_positive _)

theorem productColumnOperator_entry (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (T : Fin n → HermitianTC (CanonicalCopy 1))
    (hn : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1)
    (hs : ∀ i, HasSum (fun k => rankOneHermitian (v i k)) (T i))
    (a b : Occupation (ABModes n)) :
    operator (productColumnOperator n v) (occupationKet b) a =
      ∏ i, operator (T i) (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i) := by
  have h := occupationEntry_hasSum (productColumnOperator_hasSum n v hn) a b
  have hi (i : Fin n) := occupationEntry_hasSum (hs i)
    (copyOccupationCopies n a i) (copyOccupationCopies n b i)
  have hp := finiteProduct_hasSum_complex n _ _ hi
  apply h.unique
  convert hp using 1
  ext k
  simp only [productEveColumn, copyProduct_apply, map_prod, Finset.prod_mul_distrib]

omit [Countable J] in
theorem productEveColumn_gram (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (p : Fin n → J → ℝ)
    (hg : ∀ i j k, inner ℂ (v i j) (v i k) = if j = k then (p i j : ℂ) else 0)
    (j k : Fin n → J) :
    inner ℂ (productEveColumn n v j) (productEveColumn n v k) =
      if j = k then ((∏ i, p i (j i) : ℝ) : ℂ) else 0 := by
  classical
  rw [productEveColumn, productEveColumn, copyProduct_inner]
  simp only [hg]
  by_cases hj : j = k
  · subst k
    simp
  · rw [if_neg hj]
    have hne : ¬ ∀ i, j i = k i := fun h => hj (funext h)
    obtain ⟨i,hi⟩ := not_forall.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end CVQKD.Components
