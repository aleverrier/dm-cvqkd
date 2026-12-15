import CVQKD.Components.TwoModeGaussianIntegral
import CVQKD.VirtualSymmetry.Geometry

/-!
# Products of the exact two-mode scalar Gaussian

The Hilbert volume on the original complex Euclidean amplitude coordinates is
transported to ordinary complex product volume, with no implicit scalar factor.
The formulas include the empty product (`n = 0`).
-/

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace CVQKD.Components

private def pairIndexEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Fin 2 where
  toFun := Sum.elim (fun r => (r, 0)) (fun r => (r, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv p := by cases p <;> simp
  right_inv p := by rcases p with ⟨r, k⟩; fin_cases k <;> simp

private def piPairCoordinates (n : ℕ) :
    ((Fin n × Fin 2) → ℂ) ≃ᵐ (Fin n → ℂ × ℂ) :=
  (((MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin 2 => ℂ)
    (pairIndexEquiv n)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℂ))).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (Fin n)).symm

private theorem piPairCoordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (piPairCoordinates n) volume volume :=
  (volume_measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin n)).symm.comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℂ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n × Fin 2 => ℂ)
        (pairIndexEquiv n)).symm)

private def euclideanPairCoordinates (n : ℕ) :
    EuclideanSpace ℂ (Fin n × Fin 2) ≃ᵐ (Fin n → ℂ × ℂ) :=
  (MeasurableEquiv.toLp 2 ((Fin n × Fin 2) → ℂ)).symm.trans (piPairCoordinates n)

private theorem euclideanPairCoordinates_apply (n : ℕ)
    (α : EuclideanSpace ℂ (Fin n × Fin 2)) (r : Fin n) :
    euclideanPairCoordinates n α r = (α (r, 0), α (r, 1)) := rfl

private theorem euclideanPairCoordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (euclideanPairCoordinates n) volume volume :=
  (piPairCoordinates_measurePreserving n).comp
    (CVQKD.VirtualSymmetry.complex_volume_preserving_ofLp (Fin n × Fin 2))

/-- Global integrability on the original finite complex Euclidean amplitude
space, for independent displacements in every copy. -/
theorem integrable_productTwoModeGaussian (n : ℕ) (a b : Fin n → ℂ) {h : ℂ}
    (hh : ‖h‖ ^ 2 < 1) :
    Integrable (fun α : EuclideanSpace ℂ (Fin n × Fin 2) =>
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (α (r, 0)) (α (r, 1))) := by
  have hf : Integrable (fun p : Fin n → ℂ × ℂ =>
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (p r).1 (p r).2) :=
    Integrable.fintype_prod (fun r => integrable_twoModeGaussian (a r) (b r) hh)
  exact (euclideanPairCoordinates_measurePreserving n).integrable_comp_of_integrable hf

/-- Exact product integral with the actual complex Euclidean Lebesgue volume.
The empty product has the same normalization on both sides. -/
theorem integral_productTwoModeGaussian (n : ℕ) (a b : Fin n → ℂ) {h : ℂ}
    (hh : ‖h‖ ^ 2 < 1) :
    (∫ α : EuclideanSpace ℂ (Fin n × Fin 2),
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (α (r, 0)) (α (r, 1))) =
      ∏ r : Fin n, (Real.pi ^ 2 / (1 - ‖h‖ ^ 2)) *
        Real.exp (‖b r‖ ^ 2 + ‖a r + h * conj (b r)‖ ^ 2 / (1 - ‖h‖ ^ 2)) := by
  have he := (euclideanPairCoordinates_measurePreserving n).integral_comp
    (euclideanPairCoordinates n).measurableEmbedding
    (fun p : Fin n → ℂ × ℂ =>
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (p r).1 (p r).2)
  change (∫ α : EuclideanSpace ℂ (Fin n × Fin 2),
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (α (r, 0)) (α (r, 1))) =
    ∫ p : Fin n → ℂ × ℂ,
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (p r).1 (p r).2 at he
  rw [he, integral_fintype_prod_volume_eq_prod
    (fun (r : Fin n) (p : ℂ × ℂ) => twoModeGaussian (a r) (b r) h p.1 p.2)]
  simp_rw [integral_twoModeGaussian _ _ hh]

end CVQKD.Components
