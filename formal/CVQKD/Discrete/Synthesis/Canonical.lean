import CVQKD.Discrete.Synthesis.Individual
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

variable {K q : ℕ} {η : ℝ}

theorem canonical_radial (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (hq : 0 < q) (herr : errorBound n (K+q-1) η < 1)
    {ρ : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace.re ≤ 1) :
    ∃ g : ArrayCoeff K q, RadialExpansion n η g (physicalEveEquiv n (canonicalVector n K ρ)) := by
  let ψ := canonicalVector n K ρ
  let v (i : Fin (K+1) × Fin q) := duplicate n i.2 i.1 ψ
  have hc := fun m : Fin q => canonical_duplicates (by omega) hρ m
  have hm : ∀ i, v i ∈ pairCutoff n (K+q-1) := fun i => (hc i.2).1 i.1
  choose g hi h2 hu he using fun i => duplicate_coefficients (q := q) hn h0 h1 herr (hm i)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨g,hi,h2,?_,?_⟩
  · have hh : ∑ i, ‖v i‖^2 ≤ (q:ℝ) := by
      rw [Fintype.sum_prod_type_right]
      exact (Finset.sum_le_sum (fun m _ => (hc m).2.1.trans ht)).trans_eq (by simp)
    rw [show (∫ Λ, radialEnergy g Λ ∂truncatedMeasure n η) = ∑ i,
          ∫ Λ, ‖g i Λ‖^2 ∂truncatedMeasure n η from integral_finsetSum _ (fun i _ => h2 i)]
    refine (Finset.sum_le_sum (fun i _ => hu i)).trans ?_
    rw [← Finset.mul_sum,← Finset.sum_div]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh
      (sub_pos.mpr herr).le) (sq_nonneg ((q:ℝ)⁻¹))).trans_eq ?_
    field_simp
  · rw [copyPiece,Fintype.sum_prod_type_right]
    simp only [he,map_smul,v,← Finset.smul_sum]
    have hl := fun m : Fin q => (hc m).2.2
    unfold ψ
    simp_rw [hl]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0)]

end CVQKD.Discrete
