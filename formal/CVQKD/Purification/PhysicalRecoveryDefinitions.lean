import CVQKD.Purification.PhysicalFlag
import CVQKD.Purification.PhysicalOperators

noncomputable section
open scoped ComplexConjugate
namespace CVQKD.Purification
open CVQKD.TraceClass CVQKD.Fock CVQKD.Resolution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def inputMarginal (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E)) :
    Matrix (ABIndex n K) (ABIndex n K) ℂ := marginal (compressEve K rho)

/-- The requested channel has the whole canonical cutoff trace-class space
as its domain, not merely the Schmidt support. -/
def physicalRecovery (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E)) (e0 : E) :
    TC (ABFinite n K) →ₗ[ℂ] TC (Blocks (Flag n K) E) :=
  recoveryMap (finiteFlagged n K (compressEve K rho)) (flagFallback (fallbackFlag n K) e0)

/-- id_AB tensor R on the two actual finite physical supports, returned in
the full AB tensor E tensor flag Hilbert space. PhysicalCoordinates is literal
occupation compression; the simple-tensor identity is proved separately. -/
def applyPhysicalRecovery (n K : ℕ)
    (R : TC (ABFinite n K) →ₗ[ℂ] TC (Blocks (Flag n K) E)) (T : TC (PhysicalSpace n)) :
    TC (EveSpace (Occupation (ABModes n)) (Blocks (Flag n K) E)) :=
  includeEve K (amplification (R.comp matrixEquiv.toLinearMap) (physicalCoordinates n K T))

end CVQKD.Purification
