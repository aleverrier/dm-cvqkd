import CVQKD.Parallel.Reconciliation.Reconstruction
import CVQKD.Parallel.Reconciliation.AcceptanceBox
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Data.ZMod.Basic

/-! The fixed-code, fixed-length pre-hashing protocol. The decoder cannot
receive the verification seed: its guess is fixed from X,C0,HZ first. All
public data-dependent messages are C0, the m-bit syndrome and the r-bit tag.
The ready and accepted flags are fixed on the accepted branch. -/
noncomputable section
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

abbrev Syndrome (m : ℕ) := Fin m → ZMod 2
abbrev VerificationTag (r : ℕ) := Fin r → Bool

/-- Successful guesses and decoder failure form a finite discrete register. -/
instance rawGuessMeasurableSpace (n : ℕ) : MeasurableSpace (Option (RawTargets n)) := ⊤

instance rawGuessDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Option (RawTargets n)) := ⟨fun _ => trivial⟩

/-- Every announced syndrome value is an m-bit binary vector. -/
theorem syndrome_card (m : ℕ) : Fintype.card (Syndrome m) = 2 ^ m := by
  simp [Syndrome]

theorem verificationTag_card (r : ℕ) : Fintype.card (VerificationTag r) = 2 ^ r := by
  simp [VerificationTag]

/-- Literal multiplication HZ with the exact block-major 2n-bit target encoding. -/
def binarySyndrome (n m : ℕ) (hn : 4 ∣ n)
    (H : Matrix (Fin m) (Fin (2*n)) (ZMod 2)) (z : RawTargets n) : Syndrome m :=
  H.mulVec (fun j => if (rawTargetEquiv n hn z) j then 1 else 0)

/-- Fixed public protocol data. The two-universal collision condition is an
explicit property of the chosen verification family, not an output-state
hypothesis. Neither the code nor the verification length depends on the data. -/
structure ReconciliationProtocol (n m r : ℕ) (q : Quantization) (F : Type*) [Fintype F] where
  divisible : 4 ∣ n
  n_pos : 0 < n
  verification_pos : 0 < r
  rectangle : GramRectangle
  alice_upper_pos : 0 < rectangle.upper 0
  bob_upper_pos : 0 < rectangle.upper 1
  radiusMax_bound : Real.sqrt ((n : ℝ) * rectangle.upper 1) ≤ q.radiusMax
  H : Matrix (Fin m) (Fin (2*n)) (ZMod 2)
  decoder : Outcome n → Announcement n q → Syndrome m → Option (RawTargets n)
  decoder_measurable : ∀ c s, Measurable (fun X => decoder X c s)
  verification : F → RawTargets n → VerificationTag r
  seedProbability : F → ℝ
  seed_nonneg : ∀ f, 0 ≤ seedProbability f
  seed_sum : ∑ f, seedProbability f = 1
  twoUniversal : ∀ z z' : RawTargets n, z ≠ z' →
    (∑ f, if verification f z = verification f z' then seedProbability f else 0) ≤
      (2 : ℝ) ^ (-(r : ℤ))

namespace ReconciliationProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
    (P : ReconciliationProtocol n m r q F)

def syndrome (z : RawTargets n) : Syndrome m := binarySyndrome n m P.divisible P.H z

def guess (z : RawTargets n) (p : Outcome n × Outcome n) : Option (RawTargets n) :=
  P.decoder p.1 (announce n P.divisible q z p.2) (P.syndrome z)

/-- Decoder measurability on the actual full record follows from its fixed
measurable X dependence and the actual finite announcement map. -/
theorem measurable_guess (z : RawTargets n) : Measurable (P.guess z) := by
  have h : Measurable (fun p : Outcome n × Announcement n q =>
      P.decoder p.1 p.2 (P.syndrome z)) :=
    measurable_from_prod_countable_left (fun c => P.decoder_measurable c _)
  exact h.comp (measurable_fst.prodMk
    ((measurable_announce n P.divisible q z).comp measurable_snd))

/-- Alice's actual endpoint test on fixed finite soft data and her fixed guess. -/
def certifiedAccept (X : Outcome n) (c : Announcement n q) (zhat : RawTargets n) : Prop :=
  boxAccepted P.rectangle n X (reconstruct n P.divisible q zhat c)
    (bobLower n q c) (bobUpper n q c)
    (reconstructionBudget n q (P.rectangle.upper 1))

theorem measurableSet_certifiedAccept (c : Announcement n q) (zhat : RawTargets n) :
    MeasurableSet {X | P.certifiedAccept X c zhat} :=
  measurableSet_boxAccepted P.rectangle n _ _ _ _

/-- Bob's inclusive continuous norm test. -/
def bobAccept (Y : Outcome n) : Prop := ‖Y‖ ^ 2 ≤ (n : ℝ) * P.rectangle.upper 1

theorem measurableSet_bobAccept : MeasurableSet {Y | P.bobAccept Y} :=
  measurableSet_le (measurable_norm.pow_const 2) measurable_const

/-- Actual accepted branch: guess first, then independent seed and tag, then
Alice's full-box test. `none` never accepts. -/
def accepted (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) : Prop :=
  P.bobAccept p.2 ∧ ∃ zhat, P.guess z p = some zhat ∧
    P.verification f zhat = P.verification f z ∧
    P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat

/-- The good branch is a mathematical restriction to the correct target;
there is no extra equality test performed by the parties. -/
def goodAccepted (z : RawTargets n) (p : Outcome n × Outcome n) : Prop :=
  P.bobAccept p.2 ∧ P.guess z p = some z ∧
    P.certifiedAccept p.1 (announce n P.divisible q z p.2) z

theorem goodAccepted_iff (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) :
    P.goodAccepted z p ↔ P.accepted z f p ∧ P.guess z p = some z := by
  constructor
  · rintro ⟨hB, hg, hc⟩
    exact ⟨⟨hB, z, hg, rfl, hc⟩, hg⟩
  · rintro ⟨⟨hB, zhat, hg, _hv, hc⟩, hz⟩
    have he : zhat = z := Option.some.inj (hg.symm.trans hz)
    subst zhat
    exact ⟨hB, hz, hc⟩

/-- With finite announcements, the X-dependent whole-box predicate remains
measurable on full continuous records. -/
theorem measurableSet_actualCertified (z zhat : RawTargets n) :
    MeasurableSet {p : Outcome n × Outcome n |
      P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat} := by
  have he : {p : Outcome n × Outcome n |
      P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat} =
      ⋃ c : Announcement n q,
        {p | announce n P.divisible q z p.2 = c} ∩
          {p | P.certifiedAccept p.1 c zhat} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨_, rfl, h⟩
    · rintro ⟨c, hc, h⟩
      simpa only [hc] using h
  rw [he]
  apply MeasurableSet.iUnion
  intro c
  exact ((measurableSet_singleton c).preimage
    ((measurable_announce n P.divisible q z).comp measurable_snd)).inter
      ((P.measurableSet_certifiedAccept c zhat).preimage measurable_fst)

theorem measurableSet_goodAccepted (z : RawTargets n) :
    MeasurableSet {p | P.goodAccepted z p} := by
  exact (P.measurableSet_bobAccept.preimage measurable_snd).inter
    (((measurableSet_singleton (some z)).preimage (P.measurable_guess z)).inter
      (P.measurableSet_actualCertified z z))

theorem measurableSet_accepted (z : RawTargets n) (f : F) :
    MeasurableSet {p | P.accepted z f p} := by
  apply (P.measurableSet_bobAccept.preimage measurable_snd).inter
  change MeasurableSet {p | ∃ zhat, _}
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro zhat
  exact ((measurableSet_singleton (some zhat)).preimage (P.measurable_guess z)).inter
    ((MeasurableSet.const _).inter (P.measurableSet_actualCertified z zhat))

/-- Every radial alphabet symbol is nonnegative, even on inputs that abort. -/
theorem announcedRadius_nonneg (_P : ReconciliationProtocol n m r q F) (c : BlockAnnouncement q) : 0 ≤ announcedRadius q c := by
  apply mul_nonneg q.deltaR_pos.le
  have h := (Finset.mem_Icc.mp c.1.property).1
  exact_mod_cast h

/-- The certified Bob interval is nonempty for every finite announcement. -/
theorem bobLower_le_bobUpper (P : ReconciliationProtocol n m r q F) (c : Announcement n q) : bobLower n q c ≤ bobUpper n q c := by
  apply Finset.sum_le_sum
  intro b _
  have h := P.announcedRadius_nonneg (c b)
  nlinarith [q.deltaR_pos]

/-- The implemented inclusive endpoint comparisons are exactly whole-box inclusion. -/
theorem certifiedAccept_iff_subset (X : Outcome n) (c : Announcement n q)
    (zhat : RawTargets n) :
    P.certifiedAccept X c zhat ↔
      certifiedBox n X (reconstruct n P.divisible q zhat c)
        (bobLower n q c) (bobUpper n q c)
        (reconstructionBudget n q (P.rectangle.upper 1)) ⊆ P.rectangle.region :=
  boxAccepted_iff_subset P.rectangle n X _ (P.bobLower_le_bobUpper c)
    (reconstructionBudget_nonneg n q _)

/-- Actual good acceptance implies the original invariant virtual event. -/
theorem goodAccepted_implies_virtual (z : RawTargets n) (p : Outcome n × Outcome n)
    (h : P.goodAccepted z p) : p ∈ virtualGramEvent n P.rectangle.region := by
  exact actual_acceptance_implies_virtual n P.n_pos P.divisible q _
    P.radiusMax_bound p.1 p.2 z _ h.1 ((P.certifiedAccept_iff_subset _ _ _).mp h.2.2)

/-- All data-dependent public messages, plus the independent public verification
seed. Ready and accept flags are fixed unit values on this accepted branch. -/
abbrev PublicTranscript (_P : ReconciliationProtocol n m r q F) :=
  Announcement n q × F × Syndrome m × VerificationTag r × Unit × Unit

/-- A concrete pre-hashing output: Z remains private, whereas all public
announcements and the verification seed are explicitly retained. -/
def output (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) :
    RawTargets n × P.PublicTranscript :=
  (z, announce n P.divisible q z p.2, f, P.syndrome z, P.verification f z, (), ())

end ReconciliationProtocol
end CVQKD.Parallel.Reconciliation
