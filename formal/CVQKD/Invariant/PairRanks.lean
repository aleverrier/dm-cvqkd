import CVQKD.Invariant.PairAlgebra

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

abbrev DegreeMultiplicities (k : ℕ) := {m : PairMultiplicity // ∑ ij, m ij = k}

instance degreeMultiplicities_finite (k : ℕ) : Finite (DegreeMultiplicities k) :=
  Finite.of_equiv (Sym PairIndex k) (Sym.equivNatSumOfFintype PairIndex k)

instance degreeMultiplicities_fintype (k : ℕ) : Fintype (DegreeMultiplicities k) :=
  Fintype.ofFinite _

theorem degreeMultiplicities_card (k : ℕ) :
    Fintype.card (DegreeMultiplicities k) = (k + 3).choose 3 := by
  rw [← Fintype.card_congr (Sym.equivNatSumOfFintype PairIndex k), Sym.card_sym_eq_choose]
  have hcard : Fintype.card PairIndex = 4 := by decide
  rw [hcard]
  rw [show 4 + k - 1 = k + 3 by omega]
  simpa using (Nat.choose_symm (show 3 ≤ k + 3 by omega))

theorem pairSector_eq_span_range (n k : ℕ) :
    pairSector n k = Submodule.span ℂ
      (Set.range (fun m : DegreeMultiplicities k => pairMonomial n m.val)) := by
  unfold pairSector
  apply congrArg (Submodule.span ℂ)
  ext v
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m.val, m.property, rfl⟩

theorem pairSector_finrank (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    Module.finrank ℂ (pairSector n k) = (k + 3).choose 3 := by
  rw [pairSector_eq_span_range, ← degreeMultiplicities_card]
  exact finrank_span_eq_card ((pairMonomial_linearIndependent n hn).comp
    (fun m : DegreeMultiplicities k => m.val) Subtype.val_injective)

abbrev CutoffMultiplicities (K : ℕ) := (k : Fin (K + 1)) × DegreeMultiplicities k.val

def cutoffMultiplicity (K : ℕ) (m : CutoffMultiplicities K) : PairMultiplicity := m.2.val

theorem cutoffMultiplicity_injective (K : ℕ) : Function.Injective (cutoffMultiplicity K) := by
  rintro ⟨k, m⟩ ⟨l, t⟩ h
  have hkl : k = l := by
    apply Fin.ext
    rw [← m.property, ← t.property]
    exact congrArg (fun m : PairMultiplicity => ∑ ij, m ij) h
  subst l
  congr 1
  exact Subtype.ext h

theorem pairCutoff_eq_span_range (n K : ℕ) :
    pairCutoff n K = Submodule.span ℂ
      (Set.range (fun m : CutoffMultiplicities K => pairMonomial n (cutoffMultiplicity K m))) := by
  apply le_antisymm
  · simp only [pairCutoff, iSup_le_iff]
    intro k hk
    rw [pairSector_eq_span_range]
    apply Submodule.span_mono
    rintro v ⟨m, rfl⟩
    exact ⟨⟨⟨k, by omega⟩, m⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨⟨k, m⟩, rfl⟩
    exact pairSector_le_pairCutoff n K k.val (by omega)
      (pairMonomial_mem_pairSector n k.val m.val m.property)

theorem cutoffMultiplicities_card (K : ℕ) :
    Fintype.card (CutoffMultiplicities K) = (K + 4).choose 4 := by
  simp only [CutoffMultiplicities, Fintype.card_sigma, degreeMultiplicities_card]
  have h := Fin.sum_univ_eq_sum_range (fun i => (i + 3).choose 3) (K + 1)
  rw [h]
  simpa [Nat.add_assoc] using Nat.sum_range_add_choose K 3

theorem pairCutoff_finrank (n : ℕ) (hn : 2 ≤ n) (K : ℕ) :
    Module.finrank ℂ (pairCutoff n K) = (K + 4).choose 4 := by
  rw [pairCutoff_eq_span_range, ← cutoffMultiplicities_card]
  exact finrank_span_eq_card ((pairMonomial_linearIndependent n hn).comp
    (cutoffMultiplicity K) (cutoffMultiplicity_injective K))

end CVQKD.Invariant
