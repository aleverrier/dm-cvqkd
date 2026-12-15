import CVQKD.Discrete.Ledger.Security
import CVQKD.Discrete.Ledger.Occupation
import CVQKD.Discrete.Ledger.Charges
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

open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {C : Constellation 64} {M : Mixing 64} (P : Tests 100000000 64 C M)
  (N : BlockChannel 100000000 E) [SeparableSpace E]
  {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] [Nonempty Key] {q : Quantization}

/-- Conditional three-radius ledger. The rate data do not establish the
displayed premises for a particular choice of the 64 physical levels. -/
theorem Tests.three_radius_ledger {η u : ℝ}
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) (hu : 47.77911 ≤ u)
    (hcap : 0 ≤ P.bob.cap) (hp0 : (100000000:ℝ) * P.bob.price 0 ≤ 40.0356)
    (hr : 0.0003072360900989 ≤ P.r) (ht : P.r ≤ 0.0003072360900990)
    (hs : P.energy.τ ≤ 3.228058503592) (hc : P.energy.cost ≤ 36.7196)
    (hB : P.bob.exponent P.t + 125 ≤ 25000000)
    (hf : FixedTilt 100000000 η 40.0356 27552585.4514 0.00254 (P.archivedDomain u))
    (D : Code 100000000 64 151906194 q)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets 100000000 → Tag)
    (hv : TwoUniversal w tag) (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → RawTargets 100000000 → Key) (hh : TwoUniversal p h)
    (htag : Fintype.card Tag = 2^36) (hkey : Fintype.card Key = 2^20548441) :
    DiscreteSecurity C N D P.score w hw tag p h (1/10^10) :=
  P.ledger_security N (K := 123163948) (ell := 20548441) (c := 58)
    (by norm_num) (by norm_num) hη hη' hu (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (P.sampling_bound hcap (by simpa only [Nat.cast_ofNat] using hp0))
    (P.three_energy hr ht hs hc) hB hf D w hw tag hv p hp h hh htag hkey

/-- Conditional seven-radius ledger. The rate data do not establish the
displayed premises for a particular choice of the 64 physical levels. -/
theorem Tests.seven_radius_ledger {η u : ℝ}
    (hη : 0.5538979 ≤ η) (hη' : η ≤ 0.55394) (hu : 47.77911 ≤ u)
    (hcap : 0 ≤ P.bob.cap) (hp0 : (100000000:ℝ) * P.bob.price 0 ≤ 25.2873)
    (hr : 0.0003036002130954 ≤ P.r) (ht : P.r ≤ 0.0003036002130955)
    (hs : P.energy.τ ≤ 3.228684907327) (hc : P.energy.cost ≤ 22.4896)
    (hB : P.bob.exponent P.t + 125 ≤ 25000000)
    (hf : FixedTilt 100000000 η 25.2873 27333001.0354 0.00246 (P.archivedDomain u))
    (D : Code 100000000 64 151906194 q)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets 100000000 → Tag)
    (hv : TwoUniversal w tag) (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → RawTargets 100000000 → Key) (hh : TwoUniversal p h)
    (htag : Fintype.card Tag = 2^36) (hkey : Fintype.card Key = 2^20768290) :
    DiscreteSecurity C N D P.score w hw tag p h (1/10^10) :=
  P.ledger_security N (K := 123182827) (ell := 20768290) (c := 37)
    (by norm_num) (by norm_num) hη hη' hu (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (P.sampling_bound hcap (by simpa only [Nat.cast_ofNat] using hp0))
    (P.seven_energy hr ht hs hc) hB hf D w hw tag hv p hp h hh htag hkey

end CVQKD.Discrete
