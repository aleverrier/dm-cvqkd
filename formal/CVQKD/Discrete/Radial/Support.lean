import CVQKD.Discrete.Radial.Shift
import CVQKD.Discrete.Radial.Units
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

variable {n : ℕ} (hn : 0 < n)
include hn

theorem shift_forward (m : ℕ) (P : ℕ → Prop) (x : CanonicalCopy n) :
    photons (ABModes n) P (((pairShift n)^m) x) =
      ((pairShift n)^m) (photons (ABModes n) (fun d => P (d + 2*m)) x) := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', radial_product,← comp_apply,← pairShift_projection hn,comp_apply,ih,
      radial_product]
    have he (d : ℕ) : d + 2*m + 2 = d + 2*(m+1) := by omega
    simp_rw [he]

theorem shift_backward (a : ℕ) (P : ℕ → Prop) (x : CanonicalCopy n) :
    ((adjoint (pairShift n))^a) (photons (ABModes n) P x) =
    photons (ABModes n) (fun d => P (d + 2*a)) (((adjoint (pairShift n))^a) x) := by
  have he : photons (ABModes n) P ∘L ((pairShift n)^a) =
      ((pairShift n)^a) ∘L photons (ABModes n) (fun d => P (d+2*a)) := by
    ext z : 1
    exact shift_forward hn a P z
  have h := congrArg (adjoint : (CanonicalCopy n →L[ℂ] CanonicalCopy n) → _) he
  rw [adjoint_comp,adjoint_comp,photon_adjoint,photon_adjoint,power_adjoint] at h
  exact DFunLike.congr_fun h x

theorem shift_nilpotent (K : ℕ) (x : CanonicalCopy n)
    (hx : photons (ABModes n) (· ≤ K) x = x) :
    ((adjoint (pairShift n))^(K+1)) x = 0 := by
  rw [← hx]
  rw [shift_backward hn]
  apply lp.ext
  funext d
  rw [photons,occupationProjection_apply,if_neg (by omega : ¬ d.degree + 2*(K+1) ≤ K)]
  rfl

theorem level_support (K a : ℕ) (x : CanonicalCopy n)
    (hx : photons (ABModes n) (· ≤ K) x = x) :
    photons (ABModes n) (· ≤ K) (((adjoint (pairShift n))^a) x) =
      ((adjoint (pairShift n))^a) x := by
  have he := shift_backward hn a (· ≤ K) x
  rw [hx] at he
  generalize ((adjoint (pairShift n))^a) x = z at *
  rw [he]
  apply lp.ext
  funext d
  rw [photons,occupationProjection_apply,photons,occupationProjection_apply]
  split_ifs <;> first | rfl | omega

theorem unit_support (K a m : ℕ) (x : CanonicalCopy n)
    (hx : photons (ABModes n) (· ≤ K) x = x) :
    photons (ABModes n) (· ≤ K+2*m) (matrixUnit (pairShift n) m a x) =
      matrixUnit (pairShift n) m a x := by
  have he : (fun d => d + 2*m ≤ K + 2*m) = (· ≤ K) := by ext; simp
  rw [matrixUnit,comp_apply,shift_forward hn,he]
  have h := level_support hn K a x hx
  congr 1
  rw [peel,comp_apply,startLevel,sub_apply,id_apply,comp_apply,map_sub,h]
  rw [← comp_apply,← pairShift_projection hn (· ≤ K),comp_apply]
  have ht := shift_backward hn 1 (· ≤ K) (((adjoint (pairShift n))^a) x)
  simp only [pow_one,mul_one,h] at ht
  rw [← ht]

end CVQKD.Discrete
