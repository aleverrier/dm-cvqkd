import CVQKD.Fock.Coherent
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Data.Sym.Card

noncomputable section
open scoped BigOperators ComplexOrder
open MvPolynomial

namespace CVQKD.Resolution
open CVQKD.Fock

abbrev PhysicalSpace (n : ℕ) := Space (PhysicalModes n)
abbrev PairMultiplicity := Fin 2 × Fin 2 → ℕ

def pairMonomial (n : ℕ) (m : PairMultiplicity) : PhysicalSpace n :=
  polynomialVector (∏ ij : Fin 2 × Fin 2, pairPolynomial n ij.1 ij.2 ^ m ij)

def pairSector (n k : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  Submodule.span ℂ {v | ∃ m : PairMultiplicity,
    (∑ ij : Fin 2 × Fin 2, m ij) = k ∧ v = pairMonomial n m}

def pairCutoff (n K : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  ⨆ k, ⨆ (_ : k ≤ K), pairSector n k

def matrixBall : Set ParameterMatrix :=
  {A | (1 - A * A.conjTranspose).PosDef}

def normalizedSector (n k : ℕ) (A : ParameterMatrix) : PhysicalSpace n :=
  (Real.sqrt (normalizingDeterminant A)) ^ n • coherentSector n k A

def sectorMatrixElement (n k l : ℕ) (u v : PhysicalSpace n)
    (A : ParameterMatrix) : ℂ :=
  inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedSector n l A) v

def normalizedCutoff (n K : ℕ) (A : ParameterMatrix) : PhysicalSpace n :=
  ∑ k ∈ Finset.range (K + 1), normalizedSector n k A

theorem pairMonomial_mem_pairSector (n k : ℕ) (m : PairMultiplicity)
    (hm : ∑ ij, m ij = k) : pairMonomial n m ∈ pairSector n k :=
  Submodule.subset_span ⟨m, hm, rfl⟩

private theorem multiplicities_finite (k : ℕ) :
    Set.Finite {m : PairMultiplicity | ∑ ij, m ij = k} := by
  let e := Sym.equivNatSumOfFintype (Fin 2 × Fin 2) k
  have : Finite {m : PairMultiplicity // ∑ ij, m ij = k} :=
    Finite.of_equiv (Sym (Fin 2 × Fin 2) k) e
  exact Set.finite_def.mpr ⟨Fintype.ofFinite {m : PairMultiplicity // ∑ ij, m ij = k}⟩

instance pairSector_finiteDimensional (n k : ℕ) : FiniteDimensional ℂ (pairSector n k) := by
  apply FiniteDimensional.span_of_finite
  have h := (multiplicities_finite k).image (pairMonomial n)
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩

theorem pairSector_closed (n k : ℕ) : IsClosed (pairSector n k : Set (PhysicalSpace n)) :=
  (pairSector n k).closed_of_finiteDimensional

theorem pairCutoff_eq_finsetSup (n K : ℕ) :
    pairCutoff n K = (Finset.range (K + 1)).sup (pairSector n) := by
  simp only [pairCutoff, Finset.sup_eq_iSup, Finset.mem_range, Nat.lt_succ_iff]

instance pairCutoff_finiteDimensional (n K : ℕ) : FiniteDimensional ℂ (pairCutoff n K) := by
  rw [pairCutoff_eq_finsetSup]
  infer_instance

theorem pairCutoff_closed (n K : ℕ) : IsClosed (pairCutoff n K : Set (PhysicalSpace n)) :=
  (pairCutoff n K).closed_of_finiteDimensional

private theorem pairPolynomial_homogeneous (n : ℕ) (i j : Fin 2) :
    (pairPolynomial n i j).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro r _
  exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)

theorem pairMonomial_support (n k : ℕ) (m : PairMultiplicity)
    (hm : ∑ ij, m ij = k) (d : Occupation (PhysicalModes n)) (hd : d.degree ≠ 2 * k) :
    pairMonomial n m d = 0 := by
  have hpoly : (∏ ij : Fin 2 × Fin 2, pairPolynomial n ij.1 ij.2 ^ m ij).IsHomogeneous
      (∑ ij : Fin 2 × Fin 2, 2 * m ij) :=
    IsHomogeneous.prod _ _ _ (fun ij _ => (pairPolynomial_homogeneous n ij.1 ij.2).pow (m ij))
  rw [← Finset.mul_sum, hm] at hpoly
  simp only [pairMonomial, polynomialVector_apply, hpoly.coeff_eq_zero hd, mul_zero]

theorem pairSector_le_physicalDegree (n k : ℕ) :
    pairSector n k ≤ occupationDegreeSubspace
      (fun d : Occupation (PhysicalModes n) => d.degree) (2 * k) := by
  apply Submodule.span_le.mpr
  rintro v ⟨m, hm, rfl⟩ d hd
  exact pairMonomial_support n k m hm d hd

theorem pairSector_support (n k : ℕ) (u : PhysicalSpace n) (hu : u ∈ pairSector n k)
    (d : Occupation (PhysicalModes n)) (hd : d.degree ≠ 2 * k) : u d = 0 :=
  pairSector_le_physicalDegree n k hu d hd

theorem pairSector_inner_eq_zero {n k l : ℕ} (hkl : k ≠ l)
    (u v : PhysicalSpace n) (hu : u ∈ pairSector n k) (hv : v ∈ pairSector n l) :
    inner ℂ u v = 0 := by
  have h2 : 2 * k ≠ 2 * l := by omega
  exact occupationDegreeSubspace_orthogonal
    (fun d : Occupation (PhysicalModes n) => d.degree) h2
    ⟨u, pairSector_le_physicalDegree n k hu⟩ ⟨v, pairSector_le_physicalDegree n l hv⟩

end CVQKD.Resolution
