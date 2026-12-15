import CVQKD.Parallel.Probability.ThermalMGF
import CVQKD.Parallel.Probability.Common
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
set_option maxHeartbeats 800000
noncomputable section
open scoped BigOperators
namespace CVQKD.Parallel.Probability
open CVQKD.Components

theorem hasSum_fin_product (m : ℕ) (α : Fin m → Type*)
    (f : (i : Fin m) → α i → ℝ) (s : Fin m → ℝ)
    (hf : ∀ i, HasSum (f i) (s i)) (hn : ∀ i x, 0 ≤ f i x) :
    HasSum (fun x : (i : Fin m) → α i => ∏ i, f i (x i)) (∏ i, s i) := by
  induction m with
  | zero =>
      classical
      let : (i : Fin 0) → Fintype (α i) := fun i => Fin.elim0 i
      simp
  | succ m ih =>
      have ht := ih (fun i => α i.succ) (fun i => f i.succ) (fun i => s i.succ)
        (fun i => hf i.succ) (fun i => hn i.succ)
      have hp := (hf 0).mul ht ((hf 0).summable.mul_of_nonneg ht.summable (hn 0)
        (fun x => Finset.prod_nonneg (fun i _hi => hn i.succ (x i))))
      rw [← (Fin.consEquiv α).hasSum_iff]
      simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ] using hp

/-- Finite independent scalar products, established by convergent weighted sums. -/
theorem hasSum_finite_product {ι : Type*} [Fintype ι] (α : ι → Type*)
    (f : (i : ι) → α i → ℝ) (s : ι → ℝ)
    (hf : ∀ i, HasSum (f i) (s i)) (hn : ∀ i x, 0 ≤ f i x) :
    HasSum (fun x : (i : ι) → α i => ∏ i, f i (x i)) (∏ i, s i) := by
  classical
  let e := Fintype.equivFin ι
  let E := Equiv.piCongrLeft α e.symm
  have h := hasSum_fin_product (Fintype.card ι) (fun j => α (e.symm j))
    (fun j => f (e.symm j)) (fun j => s (e.symm j))
    (fun j => hf (e.symm j)) (fun j => hn (e.symm j))
  rw [← E.hasSum_iff]
  convert! h using 1
  · ext x
    exact (Fintype.prod_equiv e.symm _ _ (fun j => by simp [E])).symm
  · exact (e.symm.prod_comp s).symm

/-- Explicit independent product of occupied scalar thermal supports. -/
abbrev ThermalProductSupport {ι : Type*} (r : ι → ℝ) := (i : ι) → ThermalSupport (r i)

/-- Product weight, with one factor for every specified coordinate. -/
def thermalProductWeight {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) : ℝ := ∏ i, thermalWeight (r i) (k i).val

def thermalProductSurprisal {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) : ℝ := ∑ i, thermalSurprisal (r i) (k i)

def thermalProductEntropy {ι : Type*} [Fintype ι] (r : ι → ℝ) : ℝ :=
  ∑ i, thermalEntropy (r i)

def thermalProductCentered {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) : ℝ :=
  thermalProductSurprisal r k - thermalProductEntropy r

theorem thermalProductWeight_pos {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) : 0 < thermalProductWeight r k :=
  Finset.prod_pos (fun i _hi => (k i).property)

theorem thermalProductWeight_hasSum {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) :
    HasSum (thermalProductWeight r) 1 := by
  have h := hasSum_finite_product (fun i => ThermalSupport (r i))
    (fun i k => thermalWeight (r i) k.val) (fun _ => (1 : ℝ))
    (fun i => thermalWeight_support_hasSum (hr0 i) (hr1 i))
    (fun i k => k.property.le)
  simpa only [thermalProductWeight, Finset.prod_const_one] using! h

/-- Literal product surprisal; every logged factor and product is positive. -/
theorem thermalProductSurprisal_eq_neg_log {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) :
    thermalProductSurprisal r k = -Real.log (thermalProductWeight r k) := by
  dsimp [thermalProductSurprisal, thermalProductWeight, thermalSurprisal]
  rw [Real.log_prod (fun i _hi => (k i).property.ne'), Finset.sum_neg_distrib]

/-- Exact finite-product centered exponential sum. Independence is supplied by
this explicit product distribution, not by an additional premise. -/
theorem thermalProduct_centered_exponential_hasSum {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {z : ℝ} (hz : z < 1) :
    HasSum (fun k : ThermalProductSupport r => thermalProductWeight r k *
      Real.exp (z * thermalProductCentered r k)) (Real.exp (∑ i, thermalCumulant (r i) z)) := by
  have h := hasSum_finite_product (fun i => ThermalSupport (r i))
    (fun i k => thermalWeight (r i) k.val *
      Real.exp (z * (thermalSurprisal (r i) k - thermalEntropy (r i))))
    (fun i => Real.exp (thermalCumulant (r i) z))
    (fun i => thermal_centered_exponential_hasSum (hr0 i) (hr1 i) hz)
    (fun i k => mul_nonneg k.property.le (Real.exp_pos _).le)
  convert! h using 1
  · ext k
    dsimp [thermalProductWeight, thermalProductCentered, thermalProductSurprisal,
      thermalProductEntropy]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  · exact Real.exp_sum _ _

theorem thermalProduct_cumulant_upper {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑ i, thermalCumulant (r i) z) ≤ (Fintype.card ι : ℝ) * z ^ 2 / (2 * (1 - z)) := by
  calc
    _ ≤ ∑ _i : ι, z ^ 2 / (2 * (1 - z)) :=
      Finset.sum_le_sum (fun i _hi => thermalCumulant_upper (hr0 i) (hr1 i) hz0 hz1)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem thermalProduct_cumulant_lower {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {z : ℝ} (hz : z ≤ 0) :
    (∑ i, thermalCumulant (r i) z) ≤ (Fintype.card ι : ℝ) * z ^ 2 / 2 := by
  calc
    _ ≤ ∑ _i : ι, z ^ 2 / 2 :=
      Finset.sum_le_sum (fun i _hi => thermalCumulant_lower (hr0 i) (hr1 i) hz)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Exact thermal-product upper tail, including arbitrarily many vacuum factors. -/
theorem thermalProduct_upper_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ThermalProductSupport r,
      if Real.sqrt (2 * (Fintype.card ι : ℝ) * t) + t < thermalProductCentered r k
      then thermalProductWeight r k else 0) ≤ Real.exp (-t) := by
  apply weighted_subgamma_upper_tail (thermalProductWeight r) (thermalProductCentered r)
    (fun k => (thermalProductWeight_pos r k).le)
    (fun z => Real.exp (∑ i, thermalCumulant (r i) z))
    (by exact_mod_cast Fintype.card_pos) ht
  · intro z hz0 hz1
    exact thermalProduct_centered_exponential_hasSum r hr0 hr1 hz1
  · intro z hz0 hz1
    exact Real.exp_le_exp.mpr (thermalProduct_cumulant_upper r hr0 hr1 hz0 hz1)

/-- Exact thermal-product lower tail, with no linear t term. -/
theorem thermalProduct_lower_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ThermalProductSupport r,
      if thermalProductCentered r k < -Real.sqrt (2 * (Fintype.card ι : ℝ) * t)
      then thermalProductWeight r k else 0) ≤ Real.exp (-t) := by
  apply weighted_subgaussian_lower_tail (thermalProductWeight r) (thermalProductCentered r)
    (fun k => (thermalProductWeight_pos r k).le)
    (fun z => Real.exp (∑ i, thermalCumulant (r i) z))
    (by exact_mod_cast Fintype.card_pos) ht
  · intro z hz
    exact thermalProduct_centered_exponential_hasSum r hr0 hr1 (by linarith)
  · intro z hz
    exact Real.exp_le_exp.mpr (thermalProduct_cumulant_lower r hr0 hr1 hz)

/-- n literal copies of d thermal factors, indexed by the copy/factor pair. -/
def repeatedThermalRatios (n : ℕ) {d : ℕ} (r : Fin d → ℝ) : Fin n × Fin d → ℝ :=
  fun i => r i.2

theorem repeatedThermal_entropy (n : ℕ) {d : ℕ} (r : Fin d → ℝ) :
    thermalProductEntropy (repeatedThermalRatios n r) = n * ∑ j, thermalEntropy (r j) := by
  simp [thermalProductEntropy, repeatedThermalRatios, Fintype.sum_prod_type, nsmul_eq_mul]

/-- Manuscript upper tail for n copies of d ≥ 1 factors. -/
theorem thermal_copies_upper_tail {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (r : Fin d → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ThermalProductSupport (repeatedThermalRatios n r),
      if Real.sqrt (2 * d * n * t) + t <
        thermalProductSurprisal (repeatedThermalRatios n r) k - n * ∑ j, thermalEntropy (r j)
      then thermalProductWeight (repeatedThermalRatios n r) k else 0) ≤ Real.exp (-t) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := thermalProduct_upper_tail (repeatedThermalRatios n r) (fun i => hr0 i.2)
    (fun i => hr1 i.2) ht
  convert! h using 1
  congr 1
  ext k
  congr 1
  simp only [thermalProductCentered, repeatedThermal_entropy, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  have harg : (2 : ℝ) * d * n * t = 2 * (n * d) * t := by ring
  rw [harg]

/-- Manuscript lower tail for n copies of d ≥ 1 factors. -/
theorem thermal_copies_lower_tail {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (r : Fin d → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ThermalProductSupport (repeatedThermalRatios n r),
      if Real.sqrt (2 * d * n * t) <
        n * ∑ j, thermalEntropy (r j) - thermalProductSurprisal (repeatedThermalRatios n r) k
      then thermalProductWeight (repeatedThermalRatios n r) k else 0) ≤ Real.exp (-t) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := thermalProduct_lower_tail (repeatedThermalRatios n r) (fun i => hr0 i.2)
    (fun i => hr1 i.2) ht
  convert! h using 1
  congr 1
  ext k
  congr 1
  simp only [thermalProductCentered, repeatedThermal_entropy, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  have harg : (2 : ℝ) * d * n * t = 2 * (n * d) * t := by ring
  rw [harg]
  apply propext
  constructor <;> intro hh <;> linarith

end CVQKD.Parallel.Probability
