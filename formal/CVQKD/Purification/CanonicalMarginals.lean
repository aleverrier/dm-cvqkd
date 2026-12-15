import CVQKD.Purification.PhysicalOperators
import CVQKD.Purification.CanonicalVector

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.TraceClass CVQKD.Resolution Matrix

theorem canonicalPhysicalCoordinates (n K : ℕ) (rho : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    physicalCoordinates n K (rankOneTC (canonicalVector n K rho) (canonicalVector n K rho)) =
      vecRankOne (canonicalMatrix (physicalTwirl n K rho)) := by
  rw [canonicalVector, ← includePhysicalMatrix_vec, physicalCoordinates_include]

/-- Both literal partial traces of the actual embedded rank one. The physical
trace maps have full occupation-basis characterizations, including off-cutoff
entries, in PhysicalOperators. -/
theorem canonicalPhysicalMarginals (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hr : rho.PosSemidef) :
    physicalTraceCopy n K (rankOneTC (canonicalVector n K rho) (canonicalVector n K rho)) =
      includeMatrix K (physicalTwirl n K rho) ∧
    physicalTraceAB n K (rankOneTC (canonicalVector n K rho) (canonicalVector n K rho)) =
      includeMatrix K (physicalTwirl n K rho)ᵀ := by
  obtain ⟨hR,hL⟩ := canonicalVector_marginals n K hr
  simp only [physicalTraceCopy, physicalTraceAB, canonicalPhysicalCoordinates, hR, hL,
    and_self]

/-- Direct occupation-basis trace over every canonical-copy occupation for
the actual constructed physical vector. -/
theorem canonicalPhysicalTraceCopy_coefficient (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hr : rho.PosSemidef)
    (d f : Occupation (ABModes n)) :
    inner ℂ (occupationKet d) ((includeMatrix K (physicalTwirl n K rho)).val (occupationKet f)) =
      ∑' e : Occupation (ABModes n), inner ℂ (occupationKet (pairedOccupation n d e))
        ((rankOneTC (canonicalVector n K rho) (canonicalVector n K rho)).val
          (occupationKet (pairedOccupation n f e))) := by
  rw [← (canonicalPhysicalMarginals n K hr).1]
  simp only [canonicalVector, ← includePhysicalMatrix_vec]
  exact physicalTraceCopy_coefficient n K _ d f

theorem canonicalPhysicalTraceAB_coefficient (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hr : rho.PosSemidef)
    (e g : Occupation (ABModes n)) :
    inner ℂ (occupationKet e) ((includeMatrix K (physicalTwirl n K rho)ᵀ).val (occupationKet g)) =
      ∑' d : Occupation (ABModes n), inner ℂ (occupationKet (pairedOccupation n d e))
        ((rankOneTC (canonicalVector n K rho) (canonicalVector n K rho)).val
          (occupationKet (pairedOccupation n d g))) := by
  rw [← (canonicalPhysicalMarginals n K hr).2]
  simp only [canonicalVector, ← includePhysicalMatrix_vec]
  exact physicalTraceAB_coefficient n K _ e g

end CVQKD.Purification
