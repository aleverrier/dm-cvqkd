import CVQKD.Resolution.SectorProjection
import CVQKD.Fock.CopyTensor
import CVQKD.Operator.Definitions
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Concrete objects for the passive-action milestone. No fixed-space
identification is built into any definition. Extension correctness, isometry
and the action laws are separate proof obligations. -/
noncomputable section
open scoped BigOperators ComplexConjugate
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution

abbrev ModeUnitary (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

/-- Column-ket matrix: U on c, entrywise conjugate U on d. -/
def passiveMatrix (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (PhysicalModes n) (PhysicalModes n) ℂ :=
  Matrix.fromBlocks (Matrix.kronecker U (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
    (Matrix.kronecker (U.map (starRingEnd ℂ)) (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Dense polynomial extension of the literal one-particle ket substitution.
Its agreement with finite polynomials is proved, not assumed in this definition. -/
def passiveAction (n : ℕ) (U : ModeUnitary n) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  (polynomialVector.comp (linearSubstitution (passiveMatrix n U)).toLinearMap).extendOfNorm
    polynomialVector

/-- Fixed vectors are defined by all actual U(n) elements, independently of pairs. -/
def fixedSpace (n : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  ⨅ U : ModeUnitary n, LinearMap.ker ((passiveAction n U).toLinearMap - LinearMap.id)

def physicalPhotonSector (n q : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  occupationDegreeSubspace (fun d : Occupation (PhysicalModes n) => d.degree) q

def physicalPhotonProjection (n q : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = q)

def physicalPhotonCutoff (n Q : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree ≤ Q)

def physicalPhotonCutoffSpace (n Q : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  LinearMap.ker ((physicalPhotonCutoff n Q).toLinearMap - LinearMap.id)

def invariantSector (n q : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  fixedSpace n ⊓ physicalPhotonSector n q

def invariantCutoff (n Q : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  fixedSpace n ⊓ physicalPhotonCutoffSpace n Q

end CVQKD.Invariant
