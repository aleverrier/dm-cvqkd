import CVQKD.Discrete.Assembly.Mixture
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

open CVQKD.Energy

/-- The gap field d is an unnormalized squared amplitude difference.
All three fields can already have passed through a positive map. -/
def pairForm (x y d : HermitianTC H) (a b : ℝ) :=
  (a*b) • d + (a*(a-b)) • x + (b*(b-a)) • y

def Compatible (x y d : HermitianTC H) : Prop :=
  ∀ a b, Positive (pairForm x y d a b)

variable {x y d : HermitianTC H}

omit [CompleteSpace H] in
theorem Compatible.left (h : Compatible x y d) : Positive x := by
  simpa [pairForm] using h 1 0

omit [CompleteSpace H] in
theorem Compatible.right (h : Compatible x y d) : Positive y := by
  simpa [pairForm] using h 0 1

omit [CompleteSpace H] in
theorem Compatible.gap (h : Compatible x y d) : Positive d := by
  simpa [pairForm] using h 1 1

omit [CompleteSpace H] [CompleteSpace E] in
theorem Compatible.map (h : Compatible x y d) (Φ : HermitianTC H →ₗ[ℝ] HermitianTC E)
    (hp : ∀ a, Positive a → Positive (Φ a)) : Compatible (Φ x) (Φ y) (Φ d) := by
  intro a b
  simpa only [pairForm,map_add,map_smul] using hp _ (h a b)

theorem compatible_sandwich {ρ : HermitianTC H} (hp : Positive ρ)
    (A B : H →L[ℂ] G) :
    Compatible (sandwichMap A ρ) (sandwichMap B ρ) (sandwichMap (A-B) ρ) := by
  intro a b
  have ha (t : ℝ) (M : H →L[ℂ] G) : (t • M).adjoint = t • M.adjoint := by
    change ((t : ℂ) • M).adjoint = (t : ℂ) • M.adjoint
    rw [map_smulₛₗ]
    simp
  have he : pairForm (sandwichMap A ρ) (sandwichMap B ρ) (sandwichMap (A-B) ρ) a b =
      sandwichMap (a • A - b • B) ρ := by
    apply operator_injective
    simp only [pairForm,map_add,map_smul,sandwichMap_operator,sandwich,map_sub,ha,
      sub_comp,comp_sub,smul_comp,comp_smul]
    module
  rw [he]
  exact sandwichMap_positive _ hp

theorem compatible_vectors (u v : H) :
    Compatible (rankOneHermitian u) (rankOneHermitian v) (rankOneHermitian (u-v)) := by
  let e : ℂ := 1
  have he (z : H) : rankOne ℂ z e e = z := by simp [e]
  have h := compatible_sandwich (rankOneHermitian_positive e) (rankOne ℂ u e) (rankOne ℂ v e)
  simpa only [sandwichMap_rankOneHermitian,sub_apply,he] using h

theorem Instrument.compatible (D : Instrument H J E) (u v : J → H) :
    Compatible (D.emit u) (D.emit v) (D.emit (u-v)) := by
  intro a b
  unfold pairForm Instrument.emit
  rw [Finset.smul_sum,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply positive_finite_sum
  intro j
  exact (compatible_vectors (u j) (v j)).map
    ((diagonalBlock j).comp D.apply).toLinearMap
    (fun _ h => diagonalBlock_positive j (D.apply_positive h)) a b

end CVQKD.Discrete
