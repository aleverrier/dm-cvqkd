import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Sym.Card

/-! Hilbert-sum assembly for concrete finite occupation sectors.
The square-summability and mass identities are explicit hypotheses here; they
must be proved for the actual coherent-sector vectors before these assembly
lemmas yield a coherent-state construction. No orthonormality is assigned to
invariant pair monomials by this module. -/

noncomputable section
open Filter
open scoped ENNReal Topology
namespace CVQKD.Fock

variable {G : ℕ → Type*} [∀ k, NormedAddCommGroup (G k)]

/-- Assemble already constructed sector vectors using the existing Hilbert sum. -/
def sectorSeries (v : ∀ k, G k) (hv : Summable (fun k => ‖v k‖ ^ 2)) : lp G 2 :=
  ⟨v, memℓp_gen (by simpa using hv)⟩

@[simp] theorem sectorSeries_apply (v : ∀ k, G k)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) (k : ℕ) : sectorSeries v hv k = v k := rfl

/-- Exact convergence of the finite occupation-sector sums in Hilbert norm. -/
theorem hasSum_sectorSeries (v : ∀ k, G k) (hv : Summable (fun k => ‖v k‖ ^ 2)) :
    HasSum (fun k => lp.single 2 k (v k)) (sectorSeries v hv) :=
  lp.hasSum_single (by norm_num) (sectorSeries v hv)

theorem tendsto_sectorSeries (v : ∀ k, G k) (hv : Summable (fun k => ‖v k‖ ^ 2)) :
    Tendsto (fun K => ∑ k ∈ Finset.range K, lp.single 2 k (v k)) atTop
      (𝓝 (sectorSeries v hv)) := (hasSum_sectorSeries v hv).tendsto_sum_nat

/-- Norm is the sum of the actual sector norms, never a formal-monomial norm. -/
theorem sectorSeries_norm_sq (v : ∀ k, G k) (hv : Summable (fun k => ‖v k‖ ^ 2)) :
    ‖sectorSeries v hv‖ ^ 2 = ∑' k, ‖v k‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (sectorSeries v hv)

/-- A proved scalar mass series determines the assembled vector's norm. -/
theorem sectorSeries_norm_sq_of_hasSum (v : ∀ k, G k) {a : ℕ → ℝ} {T : ℝ}
    (hnorm : ∀ k, ‖v k‖ ^ 2 = a k) (ha : HasSum a T) :
    ∃ f : lp G 2, (∀ k, f k = v k) ∧ ‖f‖ ^ 2 = T := by
  have hv : Summable (fun k => ‖v k‖ ^ 2) := by simpa only [hnorm] using ha.summable
  refine ⟨sectorSeries v hv, fun _ => rfl, ?_⟩
  rw [sectorSeries_norm_sq]
  simpa only [hnorm] using ha.tsum_eq

variable [∀ k, InnerProductSpace ℂ (G k)]

/-- The orthogonal projection onto one exact degree coordinate. -/
def sectorProjection (k : ℕ) : lp G 2 →L[ℂ] lp G 2 :=
  (lp.singleContinuousLinearMap ℂ G 2 k).comp (lp.evalCLM ℂ G 2 k)

@[simp] theorem sectorProjection_apply (k : ℕ) (f : lp G 2) :
    sectorProjection k f = lp.single 2 k (f k) := rfl

@[simp] theorem sectorProjection_same (k : ℕ) (f : lp G 2) :
    sectorProjection k f k = f k := lp.single_apply_self 2 k (f k)

@[simp] theorem sectorProjection_other {j k : ℕ} (h : j ≠ k) (f : lp G 2) :
    sectorProjection k f j = 0 := lp.single_apply_ne 2 k (f k) h

@[simp] theorem sectorProjection_idempotent (k : ℕ) (f : lp G 2) :
    sectorProjection k (sectorProjection k f) = sectorProjection k f := by
  simp only [sectorProjection_apply, lp.single_apply_self]

theorem sectorProjection_inner_left (k : ℕ) (f g : lp G 2) :
    inner ℂ (sectorProjection k f) g = inner ℂ (f k) (g k) :=
  lp.inner_single_left k (f k) g

theorem sectorProjection_selfAdjoint (k : ℕ) (f g : lp G 2) :
    inner ℂ (sectorProjection k f) g = inner ℂ f (sectorProjection k g) := by
  rw [sectorProjection_inner_left, sectorProjection_apply, lp.inner_single_right]

@[simp] theorem sectorProjection_norm (k : ℕ) (f : lp G 2) :
    ‖sectorProjection k f‖ = ‖f k‖ := lp.norm_single (by norm_num) k (f k)

omit [∀ k, InnerProductSpace ℂ (G k)] in
/-- Exact residual energy of a finite sector cutoff. -/
theorem sectorSeries_cutoff_error (v : ∀ k, G k) (hv : Summable (fun k => ‖v k‖ ^ 2))
    (K : ℕ) :
    ‖sectorSeries v hv - ∑ k ∈ Finset.range K, lp.single 2 k (v k)‖ ^ 2 =
      (∑' k, ‖v k‖ ^ 2) - ∑ k ∈ Finset.range K, ‖v k‖ ^ 2 := by
  have h := lp.norm_compl_sum_single (p := 2) (by norm_num) (sectorSeries v hv) (Finset.range K)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, sectorSeries_apply,
    sectorSeries_norm_sq] using h

/-- Inner products of assembled vectors are the genuine sum of sector overlaps. -/
theorem sectorSeries_inner (v w : ∀ k, G k)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) (hw : Summable (fun k => ‖w k‖ ^ 2)) :
    inner ℂ (sectorSeries v hv) (sectorSeries w hw) = ∑' k, inner ℂ (v k) (w k) :=
  lp.inner_eq_tsum _ _

/-- Normalize by a positive proved squared norm; the scalar is real. -/
def normalizeSectorSeries (v : ∀ k, G k) (hv : Summable (fun k => ‖v k‖ ^ 2)) (T : ℝ) : lp G 2 :=
  (Real.sqrt T)⁻¹ • sectorSeries v hv

theorem normalizeSectorSeries_norm (v : ∀ k, G k)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) {T : ℝ} (hT : 0 < T)
    (hmass : ∑' k, ‖v k‖ ^ 2 = T) : ‖normalizeSectorSeries v hv T‖ = 1 := by
  have hf : ‖sectorSeries v hv‖ = Real.sqrt T := by
    have hs := sectorSeries_norm_sq v hv
    rw [hmass] at hs
    nlinarith [Real.sq_sqrt hT.le, norm_nonneg (sectorSeries v hv), Real.sqrt_nonneg T]
  unfold normalizeSectorSeries
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), hf]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hT))

/-- Exact degree probability after normalization, without a dimension factor. -/
theorem normalizeSectorSeries_degree_norm_sq (v : ∀ k, G k)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ‖sectorProjection k (normalizeSectorSeries v hv T)‖ ^ 2 = ‖v k‖ ^ 2 / T := by
  rw [sectorProjection_norm]
  change ‖(Real.sqrt T)⁻¹ • v k‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt hT.le, div_eq_mul_inv]
  ring

section OccupationCoordinates
variable {ι : Type*}

/-- The actual occupation basis is the canonical Hilbert basis of ℓ² coordinates. -/
def occupationBasis : HilbertBasis ι ℂ (lp (fun _ : ι => ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

theorem occupationBasis_orthonormal : Orthonormal ℂ (occupationBasis (ι := ι)) :=
  occupationBasis.orthonormal

/-- A finite occupation-amplitude function in the existing coordinate Hilbert space. -/
def finsuppToL2 (a : ι →₀ ℂ) : lp (fun _ : ι => ℂ) 2 :=
  ⟨fun i => a i, (memℓp_zero_iff.mpr a.hasFiniteSupport).of_exponent_ge (by norm_num)⟩

@[simp] theorem finsuppToL2_apply (a : ι →₀ ℂ) (i : ι) : finsuppToL2 a i = a i := rfl

/-- The occupation-coordinate embedding is complex linear. -/
def finsuppToL2Linear : (ι →₀ ℂ) →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 where
  toFun := finsuppToL2
  map_add' _ _ := rfl
  map_smul' _ _ := by
    apply lp.ext
    rfl

/-- The inner product is the actual finite sum of occupation amplitudes. -/
theorem finsuppToL2_inner (a b : ι →₀ ℂ) :
    inner ℂ (finsuppToL2 a) (finsuppToL2 b) =
      ∑ i ∈ a.support, star (a i) * b i := by
  classical
  rw [lp.inner_eq_tsum]
  simp only [finsuppToL2_apply, RCLike.inner_apply']
  apply tsum_eq_sum
  intro i hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem finsuppToL2_norm_sq (a : ι →₀ ℂ) :
    ‖finsuppToL2 a‖ ^ 2 = ∑ i ∈ a.support, ‖a i‖ ^ 2 := by
  classical
  have h : ‖finsuppToL2 a‖ ^ 2 = ∑' i, ‖a i‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (finsuppToL2 a)
  rw [h]
  apply tsum_eq_sum
  intro i hi
  simp [Finsupp.notMem_support_iff.mp hi]

/-- Different occupation degrees are orthogonal in the true coordinate inner product. -/
theorem finsuppToL2_inner_eq_zero_of_degree (degree : ι → ℕ)
    (a b : ι →₀ ℂ) {j k : ℕ} (hjk : j ≠ k)
    (ha : ∀ i ∈ a.support, degree i = j) (hb : ∀ i ∈ b.support, degree i = k) :
    inner ℂ (finsuppToL2 a) (finsuppToL2 b) = 0 := by
  classical
  rw [finsuppToL2_inner]
  apply Finset.sum_eq_zero
  intro i hi
  have hbi : i ∉ b.support := fun h => hjk ((ha i hi).symm.trans (hb i h))
  simp [Finsupp.notMem_support_iff.mp hbi]

/-- Keep exactly the indicated occupation coordinates. -/
def occupationProjectionLinear (P : ι → Prop) :
    lp (fun _ : ι => ℂ) 2 →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 := by
  classical
  refine
    { toFun := fun f => ⟨fun i => if P i then f i else 0,
        (lp.memℓp f).mono' (fun i => ?_)⟩
      map_add' := ?_
      map_smul' := ?_ }
  · split_ifs <;> simp
  · intro f g
    apply lp.ext
    funext i
    change (if P i then f i + g i else 0) =
      (if P i then f i else 0) + (if P i then g i else 0)
    split_ifs <;> simp
  · intro c f
    apply lp.ext
    funext i
    change (if P i then c • f i else 0) = c • (if P i then f i else 0)
    split_ifs <;> simp

theorem occupationProjectionLinear_apply (P : ι → Prop) (f : lp (fun _ : ι => ℂ) 2)
    (i : ι) : occupationProjectionLinear P f i = @ite ℂ (P i) (Classical.propDecidable _) (f i) 0 := rfl

/-- Degree cutoffs are contractions, with no finite-dimension factor. -/
def occupationProjection (P : ι → Prop) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  (occupationProjectionLinear P).mkContinuous 1 (by
    intro f
    simpa only [one_mul] using lp.norm_mono (p := 2) (by norm_num)
      (x := occupationProjectionLinear P f) (y := f) (fun i => by
        classical
        rw [occupationProjectionLinear_apply]
        split_ifs <;> simp))

theorem occupationProjection_apply (P : ι → Prop) (f : lp (fun _ : ι => ℂ) 2)
    (i : ι) : occupationProjection P f i = @ite ℂ (P i) (Classical.propDecidable _) (f i) 0 := rfl

@[simp] theorem occupationProjection_idempotent (P : ι → Prop) (f : lp (fun _ : ι => ℂ) 2) :
    occupationProjection P (occupationProjection P f) = occupationProjection P f := by
  classical
  apply lp.ext
  funext i
  simp only [occupationProjection_apply]
  split_ifs <;> rfl

theorem occupationProjection_selfAdjoint (P : ι → Prop) (f g : lp (fun _ : ι => ℂ) 2) :
    inner ℂ (occupationProjection P f) g = inner ℂ f (occupationProjection P g) := by
  classical
  simp only [lp.inner_eq_tsum, occupationProjection_apply]
  apply tsum_congr
  intro i
  split_ifs <;> simp

/-- The exact-degree subspace in the full occupation Hilbert space. -/
def occupationDegreeSubspace (degree : ι → ℕ) (k : ℕ) :
    Submodule ℂ (lp (fun _ : ι => ℂ) 2) where
  carrier := {f | ∀ i, degree i ≠ k → f i = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg i hi; simp [hf i hi, hg i hi]
  smul_mem' := by intro c f hf i hi; simp [hf i hi]

/-- Orthogonality follows from disjoint true occupation coordinates. -/
theorem occupationDegreeSubspace_orthogonal (degree : ι → ℕ) :
    OrthogonalFamily ℂ (fun k => occupationDegreeSubspace degree k)
      (fun k => (occupationDegreeSubspace degree k).subtypeₗᵢ) := by
  intro j k hjk f g
  change inner ℂ (f.val) (g.val) = 0
  rw [lp.inner_eq_tsum]
  suffices h : ∀ i, inner ℂ (f.val i) (g.val i) = 0 by simp only [h, tsum_zero]
  intro i
  by_cases hi : degree i = j
  · have hk : degree i ≠ k := fun hk => hjk (hi.symm.trans hk)
    simp [g.property i hk]
  · simp [f.property i hi]

/-- Square-summability of actual disjoint degree vectors is enough for norm convergence. -/
theorem summable_of_occupation_degree (degree : ι → ℕ)
    (v : ℕ → lp (fun _ : ι => ℂ) 2)
    (hdegree : ∀ k i, degree i ≠ k → v k i = 0)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) : Summable v := by
  exact ((occupationDegreeSubspace_orthogonal degree).summable_iff_norm_sq_summable
    (fun k => ⟨v k, hdegree k⟩)).mpr hv

/-- Assemble in the full occupation Hilbert space, using its actual degree subspaces. -/
theorem occupation_tsum_norm_sq (degree : ι → ℕ)
    (v : ℕ → lp (fun _ : ι => ℂ) 2)
    (hdegree : ∀ k i, degree i ≠ k → v k i = 0)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) :
    ‖∑' k, v k‖ ^ 2 = ∑' k, ‖v k‖ ^ 2 := by
  let w : ∀ k, occupationDegreeSubspace degree k := fun k => ⟨v k, hdegree k⟩
  let f : lp (fun k => occupationDegreeSubspace degree k) 2 := sectorSeries w hv
  have heq : (occupationDegreeSubspace_orthogonal degree).linearIsometry f = ∑' k, v k := rfl
  rw [← heq, LinearIsometry.norm_map]
  exact sectorSeries_norm_sq w hv

/-- The actual exact-degree projection recovers its sector from the convergent full vector. -/
theorem occupationProjection_tsum_degree (degree : ι → ℕ)
    (v : ℕ → lp (fun _ : ι => ℂ) 2)
    (hdegree : ∀ k i, degree i ≠ k → v k i = 0)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) (k : ℕ) :
    occupationProjection (fun i => degree i = k) (∑' j, v j) = v k := by
  classical
  rw [ContinuousLinearMap.map_tsum _ (summable_of_occupation_degree degree v hdegree hv)]
  have hterm : ∀ j, occupationProjection (fun i => degree i = k) (v j) =
      if j = k then v k else 0 := by
    intro j
    apply lp.ext
    funext i
    by_cases hj : j = k
    · subst j
      simp only [occupationProjection_apply, if_true]
      by_cases hi : degree i = k
      · simp [hi]
      · simp [hi, hdegree k i hi]
    · simp only [occupationProjection_apply, if_neg hj, lp.coeFn_zero, Pi.zero_apply]
      by_cases hi : degree i = k
      · have hij : degree i ≠ j := fun hij => hj (hij.symm.trans hi)
        simp [hi, hdegree j i hij]
      · simp [hi]
  simp_rw [hterm]
  exact tsum_ite_eq k (fun _ => v k)

/-- A positive proved mass gives a normalized coherent vector in the actual Fock coordinates. -/
theorem normalized_occupation_tsum_norm (degree : ι → ℕ)
    (v : ℕ → lp (fun _ : ι => ℂ) 2)
    (hdegree : ∀ k i, degree i ≠ k → v k i = 0)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) {T : ℝ}
    (hT : 0 < T) (hmass : ∑' k, ‖v k‖ ^ 2 = T) :
    ‖(Real.sqrt T)⁻¹ • ∑' k, v k‖ = 1 := by
  have hf : ‖∑' k, v k‖ = Real.sqrt T := by
    have hs := occupation_tsum_norm_sq degree v hdegree hv
    rw [hmass] at hs
    nlinarith [Real.sq_sqrt hT.le, norm_nonneg (∑' k, v k), Real.sqrt_nonneg T]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), hf]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hT))

/-- Exact occupation-degree probability of the normalized vector. -/
theorem normalized_occupation_tsum_degree_norm_sq (degree : ι → ℕ)
    (v : ℕ → lp (fun _ : ι => ℂ) 2)
    (hdegree : ∀ k i, degree i ≠ k → v k i = 0)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) {T : ℝ}
    (hT : 0 < T) (k : ℕ) :
    ‖occupationProjection (fun i => degree i = k) ((Real.sqrt T)⁻¹ • ∑' j, v j)‖ ^ 2 =
      ‖v k‖ ^ 2 / T := by
  rw [LinearMapClass.map_smul_of_tower, occupationProjection_tsum_degree degree v hdegree hv]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt hT.le, div_eq_mul_inv]
  ring

end OccupationCoordinates

end CVQKD.Fock

#print axioms CVQKD.Fock.hasSum_sectorSeries
#print axioms CVQKD.Fock.sectorSeries_norm_sq
#print axioms CVQKD.Fock.sectorProjection_selfAdjoint
#print axioms CVQKD.Fock.normalizeSectorSeries_norm
#print axioms CVQKD.Fock.normalizeSectorSeries_degree_norm_sq

#print axioms CVQKD.Fock.finsuppToL2_inner
#print axioms CVQKD.Fock.finsuppToL2_inner_eq_zero_of_degree

#print axioms CVQKD.Fock.occupationProjection_selfAdjoint
#print axioms CVQKD.Fock.summable_of_occupation_degree
#print axioms CVQKD.Fock.occupation_tsum_norm_sq
#print axioms CVQKD.Fock.occupationProjection_tsum_degree

#print axioms CVQKD.Fock.occupationBasis_orthonormal
#print axioms CVQKD.Fock.normalized_occupation_tsum_norm
#print axioms CVQKD.Fock.normalized_occupation_tsum_degree_norm_sq
