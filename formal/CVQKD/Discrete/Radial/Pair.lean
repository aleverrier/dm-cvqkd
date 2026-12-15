import CVQKD.Discrete.Radial.Polar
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

open MvPolynomial

def radialPair (n : ℕ) : MvPolynomial (ABModes n) ℂ :=
  ∑ r : Fin n, MvPolynomial.X (r,0) * MvPolynomial.X (r,1)

theorem radialPair_ne_zero (n : ℕ) (hn : 0 < n) : radialPair n ≠ 0 := by
  intro he
  have hh := congrArg (eval (fun _ => (1:ℂ))) he
  simp [radialPair, hn.ne'] at hh

theorem radialPair_homogeneous (n : ℕ) : (radialPair n).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)

def copyRotation (n : ℕ) (U : ModeUnitary n) :=
  Matrix.UnitaryGroup.map_star (abUnitary n U)

theorem copyRotation_pair (n : ℕ) (U : ModeUnitary n) :
    linearSubstitution (copyRotation n U) (radialPair n) = radialPair n := by
  have h (s t : Fin n) : ∑ r, conj (U s r) * U t r = if s = t then 1 else 0 := by
    have hU := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A t s) U.property.2
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, starRingEnd_apply,mul_comm,eq_comm] using hU
  have h0 (r : Fin n) :
      linearSubstitution (copyRotation n U) (MvPolynomial.X (r,0)) =
      ∑ s, conj (U s r) • MvPolynomial.X (s,(0:Fin 2)) := by
    simp [linearSubstitution_X,copyRotation,abUnitary,abMatrix,Fintype.sum_prod_type,Fin.sum_univ_two]
  have h1 (r : Fin n) :
      linearSubstitution (copyRotation n U) (MvPolynomial.X (r,1)) =
      ∑ s, U s r • MvPolynomial.X (s,(1:Fin 2)) := by
    simp [linearSubstitution_X,copyRotation,abUnitary,abMatrix,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [radialPair,map_sum,map_mul,h0,h1,Finset.sum_mul,Finset.mul_sum,smul_mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,h,ite_smul,eq_comm]

end CVQKD.Discrete
