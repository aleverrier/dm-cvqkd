import CVQKD.Invariant.DiagonalWeights

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

theorem physicalPhotonSector_mem_cutoff (n q : ℕ) (x : PhysicalSpace n)
    (hx : x ∈ physicalPhotonSector n q) : physicalPhotonCutoff n q x = x := by
  apply lp.ext
  funext d
  rw [physicalPhotonCutoff, occupationProjection_apply]
  split_ifs with hd
  · rfl
  · exact (hx d (by change d.degree ≠ q; omega)).symm

theorem polynomialVector_fixed_iff (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ) :
    polynomialVector p ∈ fixedSpace n ↔
      ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p := by
  rw [mem_fixedSpace]
  simp only [passiveAction_polynomial, polynomialVector_injective.eq_iff]

/-- Odd photon sectors have no fixed vectors, for every n (including n=0,1). -/
theorem invariantSector_odd (n k : ℕ) : invariantSector n (2 * k + 1) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨p, hp⟩ := finitePhotonCutoff_has_polynomial n (2 * k + 1) x
    (physicalPhotonSector_mem_cutoff n (2 * k + 1) x hx.2)
  have hfixed := (polynomialVector_fixed_iff n p).mp (hp.symm ▸ hx.1)
  change x = 0
  apply lp.ext
  funext d
  by_cases hd : d.degree = 2 * k + 1
  · by_contra hxd
    have hcoeff : coeff d p ≠ 0 := by
      intro h
      apply hxd
      rw [← hp, polynomialVector_apply, h, mul_zero]
      rfl
    have heven := fixed_polynomial_even_support n p hfixed d hcoeff
    obtain ⟨j, hj⟩ := heven
    omega
  · exact hx.2 d hd

/-- The forward inclusion is proved for the independently defined fixed space. -/
theorem pairSector_le_invariantSector (n k : ℕ) :
    pairSector n k ≤ invariantSector n (2 * k) :=
  le_inf (pairSector_le_fixedSpace n k) (pairSector_le_physicalDegree n k)

end CVQKD.Invariant
