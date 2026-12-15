import CVQKD.Invariant.PairRanks
import CVQKD.Operator.FiniteEnergy

noncomputable section
namespace CVQKD.Invariant
open CVQKD.Resolution CVQKD.Operator

/-- The existing normalization consistency bound, now with its exact binomial rank. -/
theorem normalizedCoefficient_rankLowerBound (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    (Nat.choose (K + 4) 4 : ℝ) ≤ normalizingMass n η / (1 - errorBound n K η) := by
  have h := (normalizedGaussianDomination n hn K hη0 hη1 herr).2.2.2.2.2.2
  rwa [pairCutoff_finrank n (by omega) K] at h

end CVQKD.Invariant
