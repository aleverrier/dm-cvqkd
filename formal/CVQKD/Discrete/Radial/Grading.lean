import CVQKD.Discrete.Radial.Grade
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

variable {M : Type*}

theorem photon_adjoint (P : ℕ → Prop) : adjoint (photons M P) = photons M P := by
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left]
  exact (occupationProjection_selfAdjoint _ _ _).symm

theorem photon_product (q : ℕ) (P : ℕ → Prop) (x : Space M) :
    photons M (· = q) (photons M P x) = if P q then photons M (· = q) x else 0 := by
  apply lp.ext
  funext d
  by_cases hd : d.degree = q
  · by_cases hp : P q <;> simp [photons,occupationProjection_apply,hd,hp]
  · split <;> simp [photons,occupationProjection_apply,hd]

theorem raisedGrade_rotation (n q : ℕ) (U : ModeUnitary n) (x : Space (ABModes n)) :
    raisedGrade n q (secondQuantization (copyRotation n U) x) =
    secondQuantization (copyRotation n U) (raisedGrade n q x) := by
  rw [raisedGrade_apply,gradePoly_rotation,raisedGrade_apply,secondQuantization_polynomial,
    map_mul (linearSubstitution _),copyRotation_pair]

theorem raisedGrade_in (n q : ℕ) (P : ℕ → Prop) (x : Space (ABModes n)) :
    raisedGrade n q (photons (ABModes n) P x) = if P q then raisedGrade n q x else 0 := by
  have he : gradePoly q (photons (ABModes n) P x) = if P q then gradePoly q x else 0 := by
    apply polynomialVector_injective
    rw [gradePoly_vector,photon_product]
    split <;> simp [gradePoly_vector]
  rw [raisedGrade_apply,he]
  split <;> simp [raisedGrade_apply]

theorem raisedGrade_out (n q : ℕ) (P : ℕ → Prop) (x : Space (ABModes n)) :
    photons (ABModes n) P (raisedGrade n q x) = if P (q+2) then raisedGrade n q x else 0 := by
  rw [raisedGrade_apply,photons,homogeneous_vector_projection
    ((radialPair_homogeneous n).mul (gradePoly_homogeneous q x)) P,add_comm 2]

theorem raisedGrade_null (n : ℕ) (hn : 0 < n) (q : ℕ) (x : Space (ABModes n))
    (h : raisedGrade n q x = 0) : photons (ABModes n) (· = q) x = 0 := by
  rw [raisedGrade_apply] at h
  have he := polynomialVector_injective (h.trans (map_zero polynomialVector).symm)
  rw [← gradePoly_vector, (mul_eq_zero.mp he).resolve_left (radialPair_ne_zero n hn), map_zero]

end CVQKD.Discrete
