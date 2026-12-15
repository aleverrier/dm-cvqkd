import CVQKD.Heterodyne.Covariance
import CVQKD.Heterodyne.Resolution
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Ordinary volume for the two honest optical records

The displayed records are `(x,y)`, while the optical amplitude is `(x,conj y)`.
This change of variables is an actual real Hilbert isometry after replacing
the product norm by its `L²` norm. Its Jacobian is therefore exactly one.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry

private def recordAmplitudeLinearEquiv (n : ℕ) :
    (Outcome n × Outcome n) ≃ₗ[ℝ] Amplitudes (ABModes n) where
  toFun z := recordAmplitude n z.1 z.2
  invFun α := (WithLp.toLp 2 (fun r => α (r, 0)),
    WithLp.toLp 2 (fun r => conj (α (r, 1))))
  left_inv z := by
    apply Prod.ext <;> ext r <;> simp [recordAmplitude]
  right_inv α := by
    ext ⟨r, i⟩
    fin_cases i <;> simp [recordAmplitude]
  map_add' z w := by
    ext ⟨r, i⟩
    fin_cases i <;> simp [recordAmplitude]
  map_smul' c z := by
    ext ⟨r, i⟩
    fin_cases i <;> simp [recordAmplitude, Complex.real_smul]

/-- Real Hilbert isometry implementing the literal `(x,conj y)` record convention. -/
def recordAmplitudeIsometry (n : ℕ) :
    WithLp 2 (Outcome n × Outcome n) ≃ₗᵢ[ℝ] Amplitudes (ABModes n) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Outcome n × Outcome n)).trans
    (recordAmplitudeLinearEquiv n)
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (recordAmplitude_norm_sq n z.fst z.snd).trans
      (WithLp.prod_norm_sq_eq_of_L2 z).symm

/-- The actual reversible measurable map between displayed records and amplitudes. -/
def recordAmplitudeMeasurableEquiv (n : ℕ) :
    (Outcome n × Outcome n) ≃ᵐ Amplitudes (ABModes n) :=
  (MeasurableEquiv.toLp 2 (Outcome n × Outcome n)).trans
    (recordAmplitudeIsometry n).toHomeomorph.toMeasurableEquiv

@[simp] theorem recordAmplitudeMeasurableEquiv_apply (n : ℕ) (z : Outcome n × Outcome n) :
    recordAmplitudeMeasurableEquiv n z = recordAmplitude n z.1 z.2 := rfl

/-- Literal record change of variables preserves ordinary complex Lebesgue volume. -/
theorem recordAmplitude_measurePreserving (n : ℕ) :
    MeasurePreserving (fun z : Outcome n × Outcome n => recordAmplitude n z.1 z.2)
      (volume.prod volume) volume := by
  exact (recordAmplitudeIsometry n).measurePreserving.comp
    (WithLp.volume_preserving_toLp (Outcome n) (Outcome n))

theorem integrable_recorded_opticalAmplitude_norm_sq (n : ℕ) (v : Space (ABModes n)) :
    Integrable (fun z : Outcome n × Outcome n =>
      ‖opticalAmplitude v (recordAmplitude n z.1 z.2)‖ ^ 2) (volume.prod volume) :=
  (recordAmplitude_measurePreserving n).integrable_comp_of_integrable
    (integrable_opticalAmplitude_norm_sq_volume v)

/-- Full-Fock scalar Parseval with both continuous honest records retained. -/
theorem integral_recorded_opticalAmplitude_norm_sq (n : ℕ) (v : Space (ABModes n)) :
    (∫ z : Outcome n × Outcome n,
      ‖opticalAmplitude v (recordAmplitude n z.1 z.2)‖ ^ 2 ∂volume.prod volume) =
        Real.pi ^ (2 * n) * ‖v‖ ^ 2 := by
  rw [(recordAmplitude_measurePreserving n).integral_comp
    (recordAmplitudeMeasurableEquiv n).measurableEmbedding
    (fun α => ‖opticalAmplitude v α‖ ^ 2), integral_opticalAmplitude_norm_sq_volume]
  simp only [ABModes, Fintype.card_prod, Fintype.card_fin, mul_comm n 2]

end CVQKD.Heterodyne
