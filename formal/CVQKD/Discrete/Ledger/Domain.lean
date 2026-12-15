import CVQKD.Discrete.Ledger.Budget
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

theorem archived_cutoff {a t B : ℝ} (hn : 4 ≤ n) (ht : 0 ≤ t)
    (ha : a + 125 ≤ n/4)
    (h : (1+t)^2 * (1+t*B)^(n-4) < Real.exp (a+124)) :
    1+t*B ≤ Real.exp ((a+125)/n) := by
  let z : ℝ := (a+125)/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : a+124 ≤ ((n-4:ℕ):ℝ)*z := by
    rw [Nat.cast_sub hn,Nat.cast_ofNat]
    unfold z
    rw [← mul_div_assoc,le_div_iff₀ hn']
    nlinarith
  by_contra! hh
  have hh' : Real.exp z < 1+t*B := hh
  have hw : Real.exp (a+124) ≤ (1+t*B)^(n-4) :=
    (Real.exp_le_exp.mpr he).trans (by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hh'.le _)
  exact h.not_ge (hw.trans (le_mul_of_one_le_left
    ((Real.exp_pos _).le.trans hw) (by nlinarith [sq_nonneg t])))

variable {C : Constellation m} {M : Mixing m} (P : Tests n m C M)

def Tests.archivedDomain (u : ℝ) : Set ParameterMatrix :=
  {Λ | Λ ∉ (scoreTilt P.score P.hs P.matrix).bad n (P.score.exponent P.s) u ∧
    1+P.t*bobVariance Λ ≤ Real.exp ((P.bob.exponent P.t+125)/n)}

theorem Tests.revised_subset (hn : 4 ≤ n) (hb : P.bob.exponent P.t + 125 ≤ n/4)
    {u : ℝ} {Λ : ParameterMatrix} (hΛ : Λ ∈ matrixBall)
    (h : Λ ∈ (P.removed u 124)ᶜ) : Λ ∈ P.archivedDomain u :=
  ⟨fun hbad => h (Or.inl hbad),archived_cutoff hn P.ht hb (P.kept hΛ h).2⟩

end CVQKD.Discrete
