import CVQKD.Discrete.Recovery.Physical
import CVQKD.Channels.PM

/-! Exact finite source representation. Only Alice's virtual input is
number-limited. Each signal vector lives in the full one-mode space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification
  CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels
  CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

/-- A physical distribution, independent of the labels used in the test. -/
structure Constellation (m : ℕ) where
  p : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  α : Fin m → ℂ

abbrev Mixing (m : ℕ) := Levels m ≃L[ℂ] Levels m

def entry (K : Levels m →L[ℂ] Levels m) (i j : Fin m) : ℂ := K (unitLevel j) i

theorem entry_mul (K : Levels m →L[ℂ] Levels m) (x : Levels m) (i : Fin m) :
    ∑ j, entry K i j * x j = K x i := by
  have he : ∑ j, x j • unitLevel j = x := by
    apply PiLp.ext
    intro k
    simp [blocks_sum_apply, unitLevel, PiLp.smul_apply]
  have hr := congrArg (fun z => K z i) he
  simpa only [map_sum, map_smul, blocks_sum_apply, PiLp.smul_apply, smul_eq_mul, entry,
    mul_comm] using hr

def combine (K : Levels m →L[ℂ] Levels m) (v : Fin m → Mode) (i : Fin m) : Mode :=
  ∑ j, entry K i j • v j

theorem combine_inverse (K : Mixing m) (v : Fin m → Mode) (i : Fin m) :
    combine K.toContinuousLinearMap (combine K.symm.toContinuousLinearMap v) i = v i := by
  have he (j : Fin m) : (∑ k, entry K.toContinuousLinearMap i k *
      entry K.symm.toContinuousLinearMap k j) = if j = i then 1 else 0 := by
    change (∑ k, entry K.toContinuousLinearMap i k * K.symm (unitLevel j) k) = _
    rw [entry_mul]
    simp [unitLevel, eq_comm]
  unfold combine
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, he]
  simp [ite_smul]

variable (C : Constellation m) (K : Mixing m)

def physicalRow (i : Fin m) : Mode :=
  (Real.sqrt (C.p i) : ℂ) • oneModeCoherent (C.α i)

theorem physicalRow_norm (i : Fin m) : ‖physicalRow C i‖ ^ 2 = C.p i := by
  rw [physicalRow, norm_smul, oneModeCoherent, opticalCoherent_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (C.nonneg i)]

def unscaledRow (i : Fin m) : Mode :=
  combine K.symm.toContinuousLinearMap (physicalRow C) i

def sourceZ : ℝ := ∑ i, ‖unscaledRow C K i‖ ^ 2

theorem sourceZ_pos : 0 < sourceZ C K := by
  by_contra! h
  have hz (i : Fin m) : unscaledRow C K i = 0 := by
    have hu := (Finset.single_le_sum (f := fun j => ‖unscaledRow C K j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans h
    simpa using le_antisymm hu (sq_nonneg _)
  have he (i : Fin m) : physicalRow C i = 0 := by
    rw [← combine_inverse K (physicalRow C) i]
    change combine _ (unscaledRow C K) i = 0
    simp [combine, hz]
  have ht := C.total
  simp_rw [← physicalRow_norm C, he] at ht
  simp at ht

def virtualRow (i : Fin m) : Mode :=
  (Real.sqrt (sourceZ C K) : ℂ)⁻¹ • unscaledRow C K i

def samplingMap : Levels m →L[ℂ] Levels m :=
  (Real.sqrt (sourceZ C K) : ℂ) • K.toContinuousLinearMap

theorem virtualRow_normalized : ∑ k, ‖virtualRow C K k‖ ^ 2 = 1 := by
  simp only [virtualRow, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, inv_pow, sq_abs, Real.sq_sqrt (sourceZ_pos C K).le, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (sourceZ_pos C K).ne'

theorem exact_preparation (i : Fin m) :
    combine (samplingMap C K) (virtualRow C K) i = physicalRow C i := by
  have h : (Real.sqrt (sourceZ C K) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sourceZ_pos C K)).ne'
  refine Eq.trans ?_ (combine_inverse K (physicalRow C) i)
  apply Finset.sum_congr rfl
  intro j _
  simp only [entry, samplingMap, virtualRow, smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_smul, unscaledRow]
  rw [mul_right_comm, mul_inv_cancel₀ h, one_mul]

end CVQKD.Discrete
