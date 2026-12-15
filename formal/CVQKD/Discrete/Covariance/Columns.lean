import CVQKD.Discrete.Abort.Security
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
/-- Keep the normalized columns themselves so the two spectral systems
can later be paired without an arbitrary choice of eigenvectors. -/
def unitColumn (p : I → ℝ) (v : I → H) (i : {i : I // 0 < p i}) : H :=
  ((Real.sqrt (p i.val))⁻¹ : ℂ) • v i.val

theorem unitColumn_spec
    (p : I → ℝ) (v : I → H) (T : HermitianTC H) (hp : ∀ i, 0 ≤ p i)
    (hg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0)
    (hs : HasSum (fun i => rankOneHermitian (v i)) T) :
    let e := unitColumn p v
    Orthonormal ℂ e ∧
      (∀ i, operator T (e i) = (p i.val : ℂ) • e i) ∧
      HasSum (fun i => p i.val • rankOneHermitian (e i)) T := by
  have hv (i : I) : ‖v i‖ ^ 2 = p i := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hg, if_pos rfl]
    rfl
  have hc {q : ℝ} (hq : 0 < q) : ‖((Real.sqrt q)⁻¹ : ℂ)‖ ^ 2 = q⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    rw [Real.sq_sqrt hq.le]
  let e : {i : I // 0 < p i} → H := fun i => ((Real.sqrt (p i.val))⁻¹ : ℂ) • v i.val
  have he (i : {i : I // 0 < p i}) : ‖e i‖ ^ 2 = 1 := by
    rw [show e i = ((Real.sqrt (p i.val))⁻¹ : ℂ) • v i.val from rfl,
      norm_smul, mul_pow, hc i.property, hv, inv_mul_cancel₀ i.property.ne']
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
      change (Complex.ofReal ‖e i‖) ^ 2 = Complex.ofReal 1
      rw [← Complex.ofReal_pow, he]
    · have hijv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      rw [if_neg hij]
      dsimp only [e]
      rw [inner_smul_left, inner_smul_right, hg, if_neg hijv]
      simp
  have hr (i : {i : I // 0 < p i}) : p i.val • rankOneHermitian (e i) = rankOneHermitian (v i.val) := by
    dsimp only [e]
    rw [rankOneHermitian_smul_complex, hc i.property, smul_smul,
      mul_inv_cancel₀ i.property.ne', one_smul]
  have hseries : HasSum (fun i : {i : I // 0 < p i} => p i.val • rankOneHermitian (e i)) T := by
    simp only [hr]
    apply (hasSum_subtype_iff_of_support_subset (s := {i : I | 0 < p i}) ?_).mpr hs
    intro i hi
    by_contra hip
    have hz : p i = 0 := le_antisymm (le_of_not_gt hip) (hp i)
    apply hi
    apply norm_eq_zero.mp
    rw [rankOneHermitian_norm, hv, hz]
  exact ⟨hon, orthonormal_series_eigen hon hseries, hseries⟩

omit [CompleteSpace H] in
theorem unitColumn_overlap (p : I → ℝ) (v : I → H) (i : {i : I // 0 < p i})
    (q : J → ℝ) (w : J → H) (j : {j : J // 0 < q j}) :
    q j.val * ‖inner ℂ (unitColumn q w j) (unitColumn p v i)‖^2 =
      ‖inner ℂ (w j.val) (v i.val)‖^2 / p i.val := by
  rw [unitColumn, unitColumn, inner_smul_left, inner_smul_right]
  simp only [norm_mul, Complex.norm_conj, norm_inv, Complex.norm_real,Real.norm_eq_abs,
    mul_pow,inv_pow,sq_abs,Real.sq_sqrt i.property.le,Real.sq_sqrt j.property.le]
  have hp := i.property
  have hq := j.property
  field_simp

variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

/-- Keep the joint weights, including coherences between the two bases. -/
theorem row_power {ρ : HermitianTC H} (hρ : operator ρ = A ∘L adjoint A)
    (q : J → ℝ) (hq : ∀ j, 0 < q j) (e : J → H)
    (he : ∀ j, operator ρ (e j) = (q j:ℂ) • e j)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ)
    (u : H) {s : ℝ} (hs : 0 < s) (hu : S u = (s:ℂ) • u)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    ENNReal.ofReal (‖adjoint (jointAmplitude hS A - A) u‖^2) ≤
      ∑' j, ENNReal.ofReal ((q j / s)^x * (q j * ‖inner ℂ (e j) u‖^2)) := by
  obtain ⟨z,hz,hz'⟩ := row_residual hS A u hs hu
  have hn := spectral_norm A hρ q (fun j => (hq j).le) e ht
  rw [map_sub,jointAmplitude,adjoint_adjoint,sub_apply,norm_sub_rev,hz,hn]
  apply ENNReal.tsum_le_tsum
  intro j
  have hc : A (adjoint A (e j)) = (q j:ℂ) • e j := by rw [← comp_apply,← hρ,he]
  rw [hz' (e j) (q j) (hq j).le hc,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,← ENNReal.ofReal_mul (hq j).le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (ratio_power hs (hq j).le hx hx')
    (mul_nonneg (hq j).le (sq_nonneg _))

theorem joint_rows {B K : Type*} (d : HilbertBasis K ℂ G) (b : HilbertBasis B ℂ H)
    (k : I → B) (hk : Function.Injective k) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hu : ∀ i, S (b (k i)) = (s i:ℂ) • b (k i))
    (hz : ∀ r, r ∉ Set.range k → S (b r) = 0)
    (hsup : ∀ r, S (b r) = 0 → ∀ v, inner ℂ (b r) (A v) = 0)
    {ρ : HermitianTC H} (hρ : operator ρ = A ∘L adjoint A)
    (q : J → ℝ) (hq : ∀ j, 0 < q j) (e : J → H)
    (he : ∀ j, operator ρ (e j) = (q j:ℂ) • e j)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (∑' a, ENNReal.ofReal (‖(jointAmplitude hS A - A) (d a)‖^2)) ≤
      ∑' i, ∑' j, ENNReal.ofReal ((q j / s i)^x *
        (q j * ‖inner ℂ (e j) (b (k i))‖^2)) := by
  let D := jointAmplitude hS A - A
  have hsupp : Function.support (fun r => ENNReal.ofReal (‖adjoint D (b r)‖^2)) ⊆
      Set.range k := by
    intro r hr
    by_contra hn
    have h0 := hz r hn
    have ha : adjoint A (b r) = 0 := by
      apply ext_inner_right ℂ
      intro v
      rw [adjoint_inner_left,inner_zero_left]
      exact hsup r h0 v
    exact hr (by simp [D,jointAmplitude,joint_zero hS A (b r) h0,ha])
  rw [hs_flip b d,← hk.tsum_eq hsupp]
  exact ENNReal.tsum_le_tsum fun i => row_power hS A hρ q hq e he ht
    (b (k i)) (hs i) (hu i) hx hx'

end CVQKD.Discrete
