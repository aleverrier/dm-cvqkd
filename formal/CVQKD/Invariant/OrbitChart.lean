import CVQKD.Invariant.Configurations
import CVQKD.Invariant.BlockOrbit

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

def rowSplit (n : ℕ) (hn : 2 ≤ n) : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))

def topChart (n : ℕ) (hn : 2 ≤ n) (C : Columns n) : Matrix (Fin 2) (Fin 2) ℂ :=
  (C.submatrix (rowSplit n hn) id).toRows₁

theorem canonicalColumns_split (n : ℕ) (hn : 2 ≤ n) :
    (canonicalColumns n).submatrix (rowSplit n hn) id = fromRows 1 0 := by
  ext r i
  rcases r with r | r
  · simp [canonicalColumns, rowSplit, Matrix.one_apply, Fin.ext_iff]
  · have hri : 2 + r.val ≠ i.val := by omega
    simp [canonicalColumns, rowSplit, hri]

@[simp] theorem topChart_canonical (n : ℕ) (hn : 2 ≤ n) :
    topChart n hn (canonicalColumns n) = 1 := by
  rw [topChart, canonicalColumns_split, toRows₁_fromRows]

theorem canonicalColumns_transpose_mul (n : ℕ) (hn : 2 ≤ n) :
    (canonicalColumns n).transpose * canonicalColumns n = 1 := by
  have h := submatrix_mul_equiv (canonicalColumns n).transpose (canonicalColumns n)
    id (rowSplit n hn) id
  rw [← transpose_submatrix, canonicalColumns_split, transpose_fromRows,
    fromCols_mul_fromRows] at h
  simpa using h.symm

/-- Orbit representative on a nonempty polynomial chart. Both determinants
are required only here; extension to all configurations is a separate identity. -/
theorem orbit_on_chart (n : ℕ) (hn : 2 ≤ n) (C D : Columns n)
    (ha : IsUnit (topChart n hn C)) (hM : IsUnit (C.transpose * D)) :
    ∃ h : GeneralLinearModes n,
      (h : Matrix (Fin n) (Fin n) ℂ) * canonicalColumns n = C ∧
      (h : Matrix (Fin n) (Fin n) ℂ).transpose * D =
        canonicalColumns n * (C.transpose * D) := by
  let e := rowSplit n hn
  let C' := C.submatrix e id
  let D' := D.submatrix e id
  let a := ha.unit
  let M := hM.unit
  have hCa : C'.toRows₁ = (a : Matrix (Fin 2) (Fin 2) ℂ) := ha.unit_spec.symm
  have hcontract : C'.transpose * D' = C.transpose * D := by
    simpa only [C', D', transpose_submatrix, submatrix_id_id] using
      submatrix_mul_equiv C.transpose D id e id
  have hm : (a : Matrix (Fin 2) (Fin 2) ℂ).transpose * D'.toRows₁ +
      C'.toRows₂.transpose * D'.toRows₂ = M := by
    rw [← hCa]
    have h := hcontract
    conv_lhs at h => rw [← fromRows_toRows C', ← fromRows_toRows D', transpose_fromRows,
      fromCols_mul_fromRows]
    exact h.trans hM.unit_spec.symm
  obtain ⟨h, hC, hD⟩ := block_orbit_section (n - 2) a D'.toRows₁ C'.toRows₂ D'.toRows₂ M hm
  let h' : GeneralLinearModes n := Units.map (reindexRingEquiv ℂ e).toMonoidHom h
  refine ⟨h', ?_, ?_⟩
  · apply (Matrix.reindex e.symm (Equiv.refl (Fin 2))).injective
    change ((h' : Matrix (Fin n) (Fin n) ℂ) * canonicalColumns n).submatrix e id = C'
    rw [Matrix.submatrix_mul _ _ e e id e.bijective, canonicalColumns_split n hn]
    have hh : (h' : Matrix (Fin n) (Fin n) ℂ).submatrix e e = h := by
      ext i j
      simp [h', Matrix.reindexRingEquiv, Matrix.reindexAddEquiv, Matrix.reindex_apply]
    rw [hh, hC, ← hCa, fromRows_toRows]
  · apply (Matrix.reindex e.symm (Equiv.refl (Fin 2))).injective
    change ((h' : Matrix (Fin n) (Fin n) ℂ).transpose * D).submatrix e id =
      (canonicalColumns n * (C.transpose * D)).submatrix e id
    rw [Matrix.submatrix_mul _ _ e e id e.bijective, ← transpose_submatrix]
    have hh : (h' : Matrix (Fin n) (Fin n) ℂ).submatrix e e = h := by
      ext i j
      simp [h', Matrix.reindexRingEquiv, Matrix.reindexAddEquiv, Matrix.reindex_apply]
    rw [hh]
    change (h : Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2 ⊕ Fin (n - 2)) ℂ).transpose * D' = _
    rw [← fromRows_toRows D', hD, hM.unit_spec]
    rw [Matrix.submatrix_mul _ _ e (Equiv.refl _) id (Equiv.refl _).bijective]
    simp only [Equiv.coe_refl, Matrix.submatrix_id_id]
    rw [canonicalColumns_split n hn]
    simp [fromRows_mul]

theorem fixed_polynomial_on_chart (n : ℕ) (hn : 2 ≤ n)
    (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p)
    (C D : Columns n) (ha : IsUnit (topChart n hn C)) (hM : IsUnit (C.transpose * D)) :
    eval (configuration n C D) p =
      eval (configuration n (canonicalColumns n) (canonicalColumns n * (C.transpose * D))) p := by
  obtain ⟨h, hc, hd⟩ := orbit_on_chart n hn C D ha hM
  have hD : (↑h⁻¹ : Matrix (Fin n) (Fin n) ℂ).transpose *
      (canonicalColumns n * (C.transpose * D)) = D := by
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.transpose_mul]
    simp
  have hinv := congrArg
    (eval (configuration n (canonicalColumns n) (canonicalColumns n * (C.transpose * D))))
    (fixed_polynomial_GL n p hp (transposeUnit n h))
  rw [eval_glSubstitution] at hinv
  have hgInv : (↑(transposeUnit n h)⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      (↑h⁻¹ : Matrix (Fin n) (Fin n) ℂ).transpose := rfl
  rw [hgInv, hD] at hinv
  simpa only [transposeUnit, Matrix.transpose_transpose, hc] using hinv

end CVQKD.Invariant
