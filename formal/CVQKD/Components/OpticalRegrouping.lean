import CVQKD.Components.OpticalKernel
import CVQKD.Components.RetainedDensity

/-! Ordinary optical coherent products under the original full AB/copy mode
permutation, and exact coherent kernels of the actual retained Eve vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
  CVQKD.Invariant CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

section Generic
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

def renameAmplitude (e : M ≃ N) (α : Amplitudes M) : Amplitudes N :=
  WithLp.toLp 2 (fun j => α (e.symm j))

omit [DecidableEq M] [DecidableEq N] in
theorem renameAmplitude_norm_sq (e : M ≃ N) (α : Amplitudes M) :
    ‖renameAmplitude e α‖ ^ 2 = ‖α‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, renameAmplitude]
  exact e.symm.sum_comp (fun i => ‖α i‖ ^ 2)

omit [DecidableEq M] [DecidableEq N] in
theorem opticalCoeff_renameAmplitude (e : M ≃ N) (α : Amplitudes M)
    (d : Occupation M) :
    opticalCoeff (renameAmplitude e α) (Finsupp.equivMapDomain e d) =
      opticalCoeff α d := by
  rw [opticalCoeff, renameAmplitude_norm_sq, opticalCoeff]
  congr 1
  simp only [exponentialCoeff, occupationWeight_equivMapDomain,
    Finsupp.equivMapDomain_apply, renameAmplitude]
  congr 1
  exact e.symm.prod_comp (fun i => α i ^ d i)

def sumAmplitude (α : Amplitudes M) (β : Amplitudes N) : Amplitudes (M ⊕ N) :=
  WithLp.toLp 2 (Sum.elim α β)

omit [DecidableEq M] [DecidableEq N] in
theorem sumAmplitude_norm_sq (α : Amplitudes M) (β : Amplitudes N) :
    ‖sumAmplitude α β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  simp [sumAmplitude, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]

omit [DecidableEq M] [DecidableEq N] in
theorem opticalCoeff_sumAmplitude (α : Amplitudes M) (β : Amplitudes N)
    (d : Occupation M) (e : Occupation N) :
    opticalCoeff (sumAmplitude α β) (d.sumElim e) = opticalCoeff α d * opticalCoeff β e := by
  rw [opticalCoeff, sumAmplitude_norm_sq]
  simp only [opticalCoeff, exponentialCoeff,
    occupationWeight_sumElim, Complex.ofReal_mul, sumAmplitude,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumElim_inl, Finsupp.sumElim_inr]
  have he : Real.exp (-(‖α‖ ^ 2 + ‖β‖ ^ 2) / 2) =
      Real.exp (-‖α‖ ^ 2 / 2) * Real.exp (-‖β‖ ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, Complex.ofReal_mul]
  ring

end Generic

/-- Literal full physical amplitude with honest AB and full canonical copy. -/
def fullAmplitude (n : ℕ) (α β : Amplitudes (ABModes n)) : Amplitudes (PhysicalModes n) :=
  renameAmplitude (regroupABCopy n).symm (sumAmplitude α β)

theorem fullAmplitude_norm_sq (n : ℕ) (α β : Amplitudes (ABModes n)) :
    ‖fullAmplitude n α β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  rw [fullAmplitude, renameAmplitude_norm_sq, sumAmplitude_norm_sq]

@[simp] theorem fullAmplitude_inl_zero (n : ℕ) (α β : Amplitudes (ABModes n)) (r : Fin n) :
    fullAmplitude n α β (Sum.inl (r,0)) = α (r,0) := rfl

@[simp] theorem fullAmplitude_inl_one (n : ℕ) (α β : Amplitudes (ABModes n)) (r : Fin n) :
    fullAmplitude n α β (Sum.inl (r,1)) = β (r,1) := rfl

@[simp] theorem fullAmplitude_inr_zero (n : ℕ) (α β : Amplitudes (ABModes n)) (r : Fin n) :
    fullAmplitude n α β (Sum.inr (r,0)) = α (r,1) := rfl

@[simp] theorem fullAmplitude_inr_one (n : ℕ) (α β : Amplitudes (ABModes n)) (r : Fin n) :
    fullAmplitude n α β (Sum.inr (r,1)) = β (r,0) := rfl

theorem opticalCoeff_fullAmplitude (n : ℕ) (α β : Amplitudes (ABModes n))
    (d e : Occupation (ABModes n)) :
    opticalCoeff (fullAmplitude n α β) (pairedOccupation n d e) =
      opticalCoeff α d * opticalCoeff β e := by
  rw [fullAmplitude, pairedOccupation, opticalCoeff_renameAmplitude,
    opticalCoeff_sumAmplitude]

/-- Complete Hilbert-space product identity, coefficient by coefficient. -/
theorem physicalEveEquiv_opticalCoherent (n : ℕ) (α β : Amplitudes (ABModes n)) :
    physicalEveEquiv n (opticalCoherent (fullAmplitude n α β)) =
      eveProduct (opticalCoherent α) (opticalCoherent β) := by
  apply lp.ext
  funext d
  apply lp.ext
  funext e
  simp only [physicalEveEquiv_apply, opticalCoherent_apply, opticalCoeff_fullAmplitude,
    eveProduct_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- Actual retained-Eve bra kernel before acceptance, with the unchanged Bob
record conjugation and the entire canonical copy. -/
theorem retainedVector_opticalKernel (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (z : Records n) (β : Amplitudes (ABModes n)) :
    inner ℂ (opticalCoherent β) (retainedVector n Λ z) =
      opticalGaussianAmplitude n Λ (fullAmplitude n (recordAmplitude n z.1 z.2) β) := by
  change inner ℂ (opticalCoherent β)
    ((eveKet (opticalCoherent (recordAmplitude n z.1 z.2))).adjoint
      (physicalEveEquiv n (normalizedCoherent n Λ))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, eveKet_apply,
    ← physicalEveEquiv_opticalCoherent,
    (physicalEveEquiv n).inner_map_map,
    opticalCoherent_inner_normalizedCoherent n hn Λ hΛ]

/-- The explicit four-species coupling after the actual honest/copy regrouping. -/
theorem opticalCoupling_full_record (n : ℕ) (Λ : ParameterMatrix)
    (x y : Outcome n) (β : Amplitudes (ABModes n)) :
    opticalCoupling n Λ (fullAmplitude n (recordAmplitude n x y) β) =
      ∑ r : Fin n,
        (Λ 0 0 * conj (x r) * y r + Λ 0 1 * conj (x r) * conj (β (r,0)) +
          Λ 1 0 * conj (β (r,1)) * y r + Λ 1 1 * conj (β (r,1)) * conj (β (r,0))) := by
  simp only [opticalCoupling, Fin.sum_univ_two, fullAmplitude_inl_zero,
    fullAmplitude_inl_one, fullAmplitude_inr_zero, fullAmplitude_inr_one,
    recordAmplitude_zero, recordAmplitude_one, starRingEnd_self_apply, add_assoc]

end CVQKD.Components
