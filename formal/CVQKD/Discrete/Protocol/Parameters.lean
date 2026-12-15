import CVQKD.Discrete.Protocol.Perturbation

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

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Explicit tests on the same classical record. Each can include the
other constraints through its measurable extra event. -/
structure Tests (n m : ℕ) (C : Constellation m) (M : Mixing m) where
  l : ℕ
  k : ℕ
  g : ℕ
  score : ScoreTest n m l
  bob : ScoreTest n m k
  energy : ScoreTest n m g
  s : ℝ
  t : ℝ
  r : ℝ
  hs : 0 ≤ s
  ht : 0 ≤ t
  hr : 0 ≤ r
  matrix : score.a^2 ≤ score.h
  bob_zero : bob.a = 0
  bob_only : bob.h = 0
  energy_zero : energy.a = 0
  energy_one : energy.h = 1
  bob_pass : ∀ i, score.accepted i ⊆ bob.accepted i
  energy_pass : ∀ i, score.accepted i = energy.accepted i
  score_disk : score.DiskBound s (samplingMap C M)
  bob_disk : bob.DiskBound t (samplingMap C M)
  energy_disk : energy.DiskBound r (samplingMap C M)

variable {C : Constellation m} {M : Mixing m} (P : Tests n m C M)

theorem Tests.bob_matrix : P.bob.a ^ 2 ≤ P.bob.h := by
  rw [P.bob_zero,P.bob_only]
  norm_num

def Tests.removed (u v : ℝ) :=
  excluded n (scoreTilt P.score P.hs P.matrix) (scoreTilt P.bob P.ht P.bob_matrix)
    (P.score.exponent P.s) (P.bob.exponent P.t) u v

def Tests.q (K : ℕ) := cutoffCharge n K P.r (P.energy.exponent P.r)
def Tests.truncation (K : ℕ) := P.q K + 2 * Real.sqrt (P.q K)

def Tests.bound (K : ℕ) (η u v : ℝ) :=
  let d := (Real.exp (-u) + Real.exp (-v)) * (1 / (1 - errorBound n K η))
  P.truncation K + (d + 2 * Real.sqrt ((1 + P.truncation K) * d))

theorem Tests.energy_eq (z : Sample n m) :
    readDensity (E := E) P.score (samplingMap C M) z =
      readDensity P.energy (samplingMap C M) z := by
  simp only [readDensity,readout,P.energy_pass]

/-- Every surviving parameter passes the nonlinear score and the independent
Bob-only test. A point on either threshold belongs to the removed region. -/
theorem Tests.kept {X : ParameterMatrix} (hX : X ∈ matrixBall)
    {u v : ℝ} (h : X ∉ P.removed u v) :
    let A := aliceVariance X
    let B := bobVariance X
    let z := recordedCorrelation X
    let D := 1 + P.s * (B + P.score.h*A - 2*P.score.a*z.re) +
      P.s^2 * (P.score.h-P.score.a^2) * (A*B-‖z‖^2)
    ((1+P.s*P.score.h)*(1+P.s))^2 * D^(n-4) <
      Real.exp (P.score.exponent P.s + u) ∧
    (1+P.t)^2 * (1+P.t*B)^(n-4) < Real.exp (P.bob.exponent P.t + v) := by
  have ha := lt_of_not_ge (show ¬Real.exp (P.score.exponent P.s + u) ≤
      (scoreTilt P.score P.hs P.matrix).J^2 * (scoreTilt P.score P.hs P.matrix).D X^(n-4)
      from fun hu => h (Or.inl hu))
  have hb := lt_of_not_ge (show ¬Real.exp (P.bob.exponent P.t + v) ≤
      (scoreTilt P.bob P.ht P.bob_matrix).J^2 * (scoreTilt P.bob P.ht P.bob_matrix).D X^(n-4)
      from fun hv => h (Or.inr hv))
  rw [OpticalTilt.D_record _ hX] at ha hb
  refine ⟨ha,?_⟩
  simpa [OpticalTilt.J,scoreTilt,P.bob_zero,P.bob_only] using hb

variable [SeparableSpace E] (N : BlockChannel n E)

theorem Tests.cutoff_distance (K : ℕ) :
    (∫ z, ‖dataField P.score C M N z - readDensity P.score (samplingMap C M) z
      (photonTruncate K (sourceInput C M N))‖ ∂sampleMeasure n m) ≤ P.truncation K := by
  unfold dataField
  simp_rw [P.energy_eq]
  exact accepted_cutoff P.energy C M N K P.hr P.energy_one P.energy_zero P.energy_disk

end CVQKD.Discrete
