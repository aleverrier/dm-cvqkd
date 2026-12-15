import CVQKD.TraceClass.PositiveSeries

/-! The elementary eigenvector and support consequences of a positive
orthonormal rank-one series in the genuine trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.TraceClass.HermitianTC
open InnerProductSpace
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem orthonormal_series_eigen {T : HermitianTC H} {p : I → ℝ} {e : I → H}
    (he : Orthonormal ℂ e) (hs : HasSum (fun i => p i • rankOneHermitian (e i)) T) (i : I) :
    operator T (e i) = (p i : ℂ) • e i := by
  classical
  have h := (ContinuousLinearMap.apply ℂ H (e i)).hasSum (operatorCLM.hasSum hs)
  change HasSum (fun j => operator (p j • rankOneHermitian (e j)) (e i)) (operator T (e i)) at h
  have hj (j : I) : operator (p j • rankOneHermitian (e j)) (e i) =
      if j = i then (p i : ℂ) • e i else 0 := by
    rw [map_smul, rankOneHermitian_operator]
    change (p j : ℂ) • (inner ℂ (e j) (e i) • e j) = _
    rw [(orthonormal_iff_ite.mp he) j i]
    by_cases hji : j = i
    · subst j; simp
    · simp [hji]
  simp only [hj] at h
  exact h.unique (hasSum_ite_eq i _)

/-- The closed span is precisely the orthogonal complement of the operator kernel.
Only strictly positive weights are allowed in this conclusion. -/
theorem positive_orthonormal_series_support {T : HermitianTC H} {p : I → ℝ} {e : I → H}
    (hp : ∀ i, 0 < p i) (he : Orthonormal ℂ e)
    (hs : HasSum (fun i => p i • rankOneHermitian (e i)) T) :
    (Submodule.span ℂ (Set.range e)).topologicalClosure =
      (LinearMap.ker (operator T).toLinearMap)ᗮ := by
  let P := Submodule.span ℂ (Set.range e)
  have hk : Pᗮ = LinearMap.ker (operator T).toLinearMap := by
    ext x
    constructor
    · intro hx
      change operator T x = 0
      have h := (ContinuousLinearMap.apply ℂ H x).hasSum (operatorCLM.hasSum hs)
      change HasSum (fun j => operator (p j • rankOneHermitian (e j)) x) (operator T x) at h
      have hz (j : I) : operator (p j • rankOneHermitian (e j)) x = 0 := by
        rw [map_smul, rankOneHermitian_operator]
        change (p j : ℂ) • (inner ℂ (e j) x • e j) = 0
        have hi := (Submodule.mem_orthogonal P x).mp hx (e j)
          (Submodule.subset_span ⟨j, rfl⟩)
        rw [hi, zero_smul, smul_zero]
      simp only [hz] at h
      exact h.unique hasSum_zero
    · intro hx
      change operator T x = 0 at hx
      have hi (i : I) : inner ℂ (e i) x = 0 := by
        have h : (p i : ℂ) * inner ℂ (e i) x = 0 := by
          calc
            _ = inner ℂ (operator T (e i)) x := by
              rw [orthonormal_series_eigen he hs, inner_smul_left, Complex.conj_ofReal]
            _ = inner ℂ (e i) (operator T x) := by
              simpa only [operator_adjoint] using
                (ContinuousLinearMap.adjoint_inner_left (operator T) x (e i))
            _ = 0 := by rw [hx, inner_zero_right]
        exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (hp i).ne')
      apply (Submodule.mem_orthogonal P x).mpr
      intro u hu
      induction hu using Submodule.span_induction with
      | mem v hv => obtain ⟨i, rfl⟩ := hv; exact hi i
      | zero => simp
      | add v w _ _ hv hw => simp only [inner_add_left, hv, hw, add_zero]
      | smul c v _ hv => simp only [inner_smul_left, hv, mul_zero]
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  exact congrArg Submodule.orthogonal hk

end CVQKD.TraceClass.HermitianTC
