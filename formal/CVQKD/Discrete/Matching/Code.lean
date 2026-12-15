import CVQKD.Discrete.Matching.Complete
import CVQKD.Parallel.Reconciliation.Protocol
import CVQKD.Parallel.Reconciliation.PrehashActual
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete


open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}

/-- Fixed public code, Bob's local pretest, and a decoder on exactly the
information available to Alice. -/
structure Code (n m t : ℕ) (q : Quantization) where
  blocks : 4 ∣ n
  parity : Matrix (Fin t) (Fin (2*n)) (ZMod 2)
  bob : Set (Outcome n)
  measurable : MeasurableSet bob
  decode : Words n m → Announcement n q → Syndrome t → Option (RawTargets n)

abbrev Message (n t : ℕ) (q : Quantization) := Announcement n q × Syndrome t

variable (D : Code n m t q) (T : ScoreTest n m l)

def Code.send (z : RawTargets n) (y : Outcome n) : Message n t q :=
  (announce n D.blocks q z y, binarySyndrome n t D.blocks D.parity z)

/-- Alice accepts the decoded word only if every consistent Bob record
passing Bob's private pretest gives an accepted optical sample. -/
def Code.certify (r : Words n m) (j : Message n t q) (a : RawTargets n) : Prop :=
  D.decode r j.1 j.2 = some a ∧
  ∀ y ∈ D.bob, D.send a y = j → y ∈ T.accepted r

def Code.weight (i : (RawTargets n × RawTargets n) × Message n t q)
    (x : Sample n m) : ℝ :=
  if D.send i.1.2 x.1 = i.2 then
    if x.1 ∈ D.bob ∧ D.certify T x.2 i.2 i.1.1 then ((2 : ℝ)^(2*n))⁻¹ else 0
  else 0

theorem Code.weight_measurable (i : (RawTargets n × RawTargets n) × Message n t q) :
    Measurable (D.weight T i) := by
  have hc : MeasurableSet {r | D.certify T r i.2 i.1.1} := Set.toFinite _ |>.measurableSet
  have hs : Measurable (D.send i.1.2) :=
    (measurable_announce _ _ _ _).prodMk measurable_const
  exact Measurable.ite ((measurableSet_singleton i.2).preimage (hs.comp measurable_fst))
    (Measurable.ite ((D.measurable.preimage measurable_fst).inter (hc.preimage measurable_snd))
      measurable_const measurable_const) measurable_const

theorem Code.weight_total (x : Sample n m) : ∑ i, D.weight T i x ≤ 1 := by
  simp only [Fintype.sum_prod_type,Code.weight,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_comm]
  have h : ∑ _ : RawTargets n, ((2 : ℝ)^(2*n))⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_univ,rawTargets_card n D.blocks,nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  refine le_trans ?_ h.le
  apply Finset.sum_le_sum
  intro z _
  let j := D.send z x.1
  let a := (D.decode x.2 j.1 j.2).getD z
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) _]
  · split <;> simp [show 0 ≤ ((2 : ℝ)^(2*n))⁻¹ by positivity]
  · intro b _ hb
    apply if_neg
    rintro ⟨_,hdec,_⟩
    apply hb
    simp [a,j,hdec]

def Code.kernel : FiniteClassicalKernel (Sample n m)
    ((RawTargets n × RawTargets n) × Message n t q) where
  weight := D.weight T
  measurable := D.weight_measurable T
  nonneg _ _ := by unfold Code.weight; split_ifs <;> positivity
  total_le_one := D.weight_total T

theorem Code.match_pass (z : RawTargets n) (j : Message n t q) (x : Sample n m)
    (hx : x ∉ scoreEvent T) : (D.kernel T).weight ((z,z),j) x = 0 := by
  change D.weight T _ _ = _
  unfold Code.weight
  split_ifs with hs hc
  · exact (hx (hc.2.2 x.1 hc.1 hs)).elim
  all_goals rfl

end CVQKD.Discrete
