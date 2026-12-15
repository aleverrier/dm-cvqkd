import CVQKD.Discrete.Ledger.Domain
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

theorem bare_disk (T : ScoreTest n m l) (h : T.h = 0) (a : T.a = 0)
    (t : ℝ) (L : Levels m →L[ℂ] Levels m) (y : ℂ) :
    (phasedMap t T.h T.a y T.q L).comp (scoreFactor m t T.h T.a y) = L := by
  have he : levelMatrix (1 : Matrix (Fin m) (Fin m) ℂ) = ContinuousLinearMap.id ℂ _ := by
    ext x i
    simp [levelMatrix_apply, Matrix.one_apply]
  simp [h,a,phasedMap,scoreW,scoreFactor_exp,Matrix.diagonal_one,he]

theorem energy_from_center {k : ℕ} (T : ScoreTest n m l) (A : ScoreTest n m k)
    (ha : A.h = 1) (hz : A.a = 0) (hq : A.q = T.q)
    (hc : 0 ≤ T.cap) (hp : ∀ z, ‖z‖ ≤ A.cap → T.price 0 ≤ A.price z)
    (s : ℝ) (L : Levels m →L[ℂ] Levels m) (h : T.DiskBound s L) : A.DiskBound (s*T.h) L := by
  intro z hZ
  have he := h 0 (by simpa using hc)
  refine le_trans ?_ (Real.exp_le_exp.mpr (hp z hZ))
  have hm : phasedMap (s*T.h) A.h A.a z A.q L = phasedMap s T.h T.a 0 T.q L := by
    ext x i
    rw [ha,hz,hq,phasedMap_apply,phasedMap_apply,scoreW,scoreW]
    push_cast
    ring_nf
  rw [hm,scoreFactor,ha,hz]
  simp only [scoreFactor,scoreShift,mul_zero,Complex.ofReal_zero,zero_mul,mul_one] at he ⊢
  exact he

variable {C : Constellation m} {M : Mixing m} (P : Tests n m C M)

theorem Tests.sampling_bound {b : ℝ} (hc : 0 ≤ P.bob.cap) (hp : n * P.bob.price 0 ≤ b) :
    frameConstant n (samplingMap C M) ≤ Real.exp b := by
  have he := P.bob_disk 0 (by simpa using hc)
  rw [bare_disk P.bob P.bob_only P.bob_zero] at he
  refine (pow_le_pow_left₀ (sq_nonneg _) he n).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hp

theorem Tests.energy_bound {K : ℕ} {r t b : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ P.r) (ht : P.r ≤ t)
    (ht' : P.energy.τ ≤ b) (hb : 0 ≤ b) {c : ℝ} (hc : P.energy.cost ≤ c)
    (he : t*(n*b)+c-((2*n+K+1 : ℕ):ℝ)*Real.log (1+r) ≤ -58.05189) :
    P.q K ≤ Real.exp (-58.05189) := by
  have hs : 0 < 1+P.r := by linarith
  have hL : Real.log (1+r) ≤ Real.log (1+P.r) :=
    Real.log_le_log (by linarith) (by linarith)
  unfold Tests.q cutoffCharge ScoreTest.exponent
  rw [← Real.exp_log (pow_pos hs (2*n+K+1)),Real.log_pow,← Real.exp_neg,← Real.exp_add,
    Real.exp_le_exp,← sub_eq_add_neg]
  refine le_trans (sub_le_sub (add_le_add ?_ hc)
    (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _))) he
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg n)) P.hr).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))

end CVQKD.Discrete
