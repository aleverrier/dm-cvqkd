import CVQKD.Discrete.Covariance.Columns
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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

def columnMoment (R x : ℝ) (p : I → ℝ) (v : I → H) (q : J → ℝ) (w : J → H)
    (i : I) (j : J) : ℝ :=
  (q j / (R*p i))^x * (‖inner ℂ (w j) (v i)‖^2 / p i)

omit [CompleteSpace H] in
theorem columnMoment_nonneg {R : ℝ} (hR : 0 < R) (x : ℝ) (p : I → ℝ) (v : I → H)
    (q : J → ℝ) (w : J → H) {i : I} {j : J} (hp : 0 ≤ p i) (hq : 0 ≤ q j) :
    0 ≤ columnMoment R x p v q w i j := by
  unfold columnMoment
  positivity

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ hn in
theorem column_majorant {B : Type*} (d : HilbertBasis B ℂ (Space (Fin n)))
    {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hx' : x ≤ 2)
    (p : I → ℝ) (v : I → CanonicalCopy n)
    (q : J → ℝ) (w : Outcome n → J → CanonicalCopy n)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hpg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0)
    (hqg : ∀ y i j, inner ℂ (w y i) (w y j) = if i = j then (q i : ℂ) else 0)
    (ht : HasSum (fun i => rankOneHermitian (v i)) (eveMarginal n Λ))
    (hz : ∀ y, HasSum (fun j => rankOneHermitian (w y j)) (bobConditional n Λ y)) :
    filterCost hn hΛ hR d ≤ ∫⁻ y : Outcome n,
      ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
      ∑' i, ∑' j, ENNReal.ofReal (columnMoment R x p v q (w y) i j) := by
  let u := unitColumn p v
  obtain ⟨ho,he,ht'⟩ := unitColumn_spec p v _ hp hpg ht
  let a := fun i : {i // 0 < p i} => p i.val
  obtain ⟨L,b,k,hk,hb,hz'⟩ := complete_spectral a u ho ht'
  let _ : Countable L := CVQKD.Heterodyne.hilbertBasis_countable b
  have hb' (i) : (R • operator (eveMarginal n Λ)) (b (k i)) = ((R * a i:ℝ):ℂ) • b (k i) := by
    rw [smul_apply,hb,show u i = unitColumn p v i from rfl,he,← Complex.coe_smul,smul_smul,
      Complex.ofReal_mul]
  have hnul (r : L) (hr : r ∉ Set.range k) : (R • operator (eveMarginal n Λ)) (b r) = 0 := by
    rw [smul_apply,hz' r hr,smul_zero]
  unfold filterCost
  apply lintegral_mono_ae
  filter_upwards [bobAmplitude_support hΛ hn hR b] with y hy
  obtain ⟨_,he',ht''⟩ := unitColumn_spec q (w y) _ hq (hqg y) (hz y)
  apply mul_le_mul' le_rfl
  refine le_trans (joint_rows (scaled_marginal_positive hΛ hn hR) (bobAmplitude n Λ y)
    d b k hk (fun i => R * a i) (fun i => mul_pos hR i.property) hb' hnul hy
    (bobAmplitude_density hΛ n y) (fun j : {j // 0 < q j} => q j.val)
    (fun j => j.property) (unitColumn q (w y)) he' ht'' hx hx') ?_
  simp only [hb,u,unitColumn_overlap,a]
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (Subtype.coe_injective (p := fun i => 0 < p i)) _)
  exact ENNReal.tsum_comp_le_tsum_of_injective (Subtype.coe_injective (p := fun j => 0 < q j))
    (fun j => ENNReal.ofReal (columnMoment R x p v q (w y) i.val j))

end CVQKD.Discrete
