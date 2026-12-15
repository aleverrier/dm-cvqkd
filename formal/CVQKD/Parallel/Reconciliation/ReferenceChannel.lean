import CVQKD.Parallel.Reconciliation.ReferenceCells
import CVQKD.Parallel.Reconciliation.ReferenceGeometry
import CVQKD.Parallel.Reconciliation.Quantization

/-! The literal total, finite-output eight-dimensional soft-announcement map.
Only its Gaussian reference law is factored. The zero-radius default remains
part of the actual map on every input, including records that later abort. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

/-- Inclusive finite radial indices, including the clipping endpoint. -/
abbrev RadialSymbol (q : Quantization) :=
  {k : ℤ // k ∈ Finset.Icc 0 (q.radialLevels : ℤ)}

/-- Inclusive signed floors: both endpoints `-J` and `J` are retained. -/
abbrev CoefficientSymbol (q : Quantization) :=
  {k : ℤ // k ∈ Finset.Icc (-(q.J : ℤ)) (q.J : ℤ)}

abbrev BlockAnnouncement (q : Quantization) :=
  RadialSymbol q × (Fin 8 → CoefficientSymbol q)

abbrev Announcement (n : ℕ) (q : Quantization) :=
  Fin (n / 4) → BlockAnnouncement q

/-- Exact finite radial data, constructed before any acceptance decision. -/
def radialSymbol (q : Quantization) (y : Block) : RadialSymbol q :=
  ⟨q.radialIndex ‖y‖, q.radialIndex_mem (norm_nonneg y)⟩

/-- Unit Euclidean coefficients satisfy the exact inclusive scalar range. -/
theorem unitBlock_coordinate_bounds (v : Block) (hv : ‖v‖ = 1) (i : Fin 8) :
    -1 ≤ v i ∧ v i ≤ 1 := by
  have h := PiLp.norm_apply_le v i
  rw [hv, Real.norm_eq_abs] at h
  exact abs_le.mp h

def coefficientSymbol (q : Quantization) (v : Block) (hv : ‖v‖ = 1)
    (i : Fin 8) : CoefficientSymbol q :=
  ⟨q.coefficientIndex (v i), q.coefficientIndex_mem (unitBlock_coordinate_bounds v hv i)⟩

/-- The actual clipped radial floor and eight signed coefficient floors. -/
def blockAnnouncement (q : Quantization) (z : TargetBits) (y : Block) :
    BlockAnnouncement q :=
  (radialSymbol q y, coefficientSymbol q (blockAlpha z y) (blockAlpha_norm z y))

/-- Canonical radius/direction cells used only to construct the reference law. -/
def canonicalBlockAnnouncement (q : Quantization) (y : Block) : BlockAnnouncement q :=
  (radialSymbol q y, coefficientSymbol q (direction y) (direction_norm y))

/-- Reading the finite radial index returns the manuscript's announced real level. -/
def radialSymbolValue (q : Quantization) (c : RadialSymbol q) : ℝ :=
  q.deltaR * (c.val : ℝ)

/-- Reading the finite signed index returns the manuscript's coefficient level. -/
def coefficientSymbolValue (q : Quantization) (c : CoefficientSymbol q) : ℝ :=
  q.deltaAlpha * (c.val : ℝ)

theorem radialSymbolValue_injective (q : Quantization) :
    Function.Injective (radialSymbolValue q) := by
  intro a b h
  apply Subtype.ext
  have hc : (a.val : ℝ) = (b.val : ℝ) :=
    mul_left_cancel₀ (ne_of_gt q.deltaR_pos) h
  exact_mod_cast hc

theorem coefficientSymbolValue_injective (q : Quantization) :
    Function.Injective (coefficientSymbolValue q) := by
  intro a b h
  apply Subtype.ext
  have hc : (a.val : ℝ) = (b.val : ℝ) :=
    mul_left_cancel₀ (ne_of_gt q.deltaAlpha_pos) h
  exact_mod_cast hc

@[simp] theorem blockAnnouncement_radius_value (q : Quantization) (z : TargetBits) (y : Block) :
    radialSymbolValue q (blockAnnouncement q z y).1 = q.radial ‖y‖ := rfl

@[simp] theorem blockAnnouncement_coefficient_value (q : Quantization) (z : TargetBits)
    (y : Block) (i : Fin 8) :
    coefficientSymbolValue q ((blockAnnouncement q z y).2 i) =
      q.coefficient (blockAlpha z y i) := rfl

/-- The total protocol announcement on the original complex record. -/
def announce (n : ℕ) (hn : 4 ∣ n) (q : Quantization) (z : RawTargets n)
    (y : Outcome n) : Announcement n q :=
  fun b => blockAnnouncement q (z b) (blockCoordinates n hn y b)

/-- The canonical finite reference cells, before Bob's abort rule. -/
def canonicalAnnounce (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (y : Outcome n) : Announcement n q :=
  fun b => canonicalBlockAnnouncement q (blockCoordinates n hn y b)

theorem measurable_direction : Measurable direction := by
  exact Measurable.ite (measurableSet_singleton (0 : Block)) measurable_const
    (measurable_norm.inv.smul measurable_id)

theorem measurable_blockAlpha (z : TargetBits) : Measurable (blockAlpha z) := by
  have he : blockAlpha z = fun y => act (fixedTargetMatrix (target z)) (direction y) := by
    funext y
    exact alpha_eq_fixedTarget _ _
  rw [he]
  exact (act (fixedTargetMatrix (target z))).continuous_of_finiteDimensional.measurable.comp
    measurable_direction

theorem measurable_radialSymbol (q : Quantization) : Measurable (radialSymbol q) :=
  (q.measurable_radialIndex.comp measurable_norm).subtype_mk

theorem measurable_coefficientSymbol {X : Type*} [MeasurableSpace X]
    (q : Quantization) {v : X → Block} (hv : Measurable v)
    (hu : ∀ x, ‖v x‖ = 1) (i : Fin 8) :
    Measurable (fun x => coefficientSymbol q (v x) (hu x) i) :=
  (q.measurable_coefficientIndex.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 8 => ℝ) i).measurable.comp hv)).subtype_mk

theorem measurable_blockAnnouncement (q : Quantization) (z : TargetBits) :
    Measurable (blockAnnouncement q z) := by
  exact (measurable_radialSymbol q).prodMk (measurable_pi_lambda _ fun i =>
    measurable_coefficientSymbol q (measurable_blockAlpha z) (blockAlpha_norm z) i)

theorem measurable_canonicalBlockAnnouncement (q : Quantization) :
    Measurable (canonicalBlockAnnouncement q) := by
  exact (measurable_radialSymbol q).prodMk (measurable_pi_lambda _ fun i =>
    measurable_coefficientSymbol q measurable_direction direction_norm i)

theorem measurable_announce (n : ℕ) (hn : 4 ∣ n) (q : Quantization) (z : RawTargets n) :
    Measurable (announce n hn q z) := by
  apply measurable_pi_lambda
  intro b
  exact (measurable_blockAnnouncement q (z b)).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin (n / 4) => Block) b).comp (blockCoordinates n hn).continuous).measurable

theorem measurable_canonicalAnnounce (n : ℕ) (hn : 4 ∣ n) (q : Quantization) :
    Measurable (canonicalAnnounce n hn q) := by
  apply measurable_pi_lambda
  intro b
  exact (measurable_canonicalBlockAnnouncement q).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin (n / 4) => Block) b).comp (blockCoordinates n hn).continuous).measurable

/-- All outputs are in an explicit finite alphabet on every input, including
records that later fail the energy test. -/
theorem announce_range_finite (n : ℕ) (hn : 4 ∣ n) (q : Quantization) (z : RawTargets n) :
    (Set.range (announce n hn q z)).Finite := Set.toFinite _

/-- All zero-block exceptions are null in the original record measure. -/
theorem blocks_ne_zero_ae (n : ℕ) (hn : 4 ∣ n) :
    ∀ᵐ y : Outcome n ∂volume, ∀ b, blockCoordinates n hn y b ≠ 0 := by
  rw [ae_all_iff]
  intro b
  exact linearMap_ne_zero_ae n (blockProjection n hn b) (blockProjection_ne_zero n hn b)

/-- The event that any real block is zero has zero mass under the literal
Gaussian density. The map itself remains defined on those exact inputs. -/
theorem gaussian_zero_block_mass (n : ℕ) (hn : 4 ∣ n) (s : ℝ) :
    (∫ y : Outcome n, if ∃ b, blockCoordinates n hn y b = 0
      then gaussianDensity n s y else 0 ∂volume) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [blocks_ne_zero_ae n hn] with y hy
  have h : ¬ ∃ b, blockCoordinates n hn y b = 0 := by
    rintro ⟨b, hb⟩
    exact hy b hb
  simp [h]

/-- The normalized reference announcement mass; it depends measurably on the
Gaussian width and has not been conditioned on acceptance. -/
def referenceMass (n : ℕ) (hn : 4 ∣ n) (q : Quantization) (s : ℝ)
    (c : Announcement n q) : ℝ :=
  gaussianCellMass n (canonicalAnnounce n hn q) s c

theorem referenceMass_nonneg (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : ℝ} (hs : 0 < s) (c : Announcement n q) : 0 ≤ referenceMass n hn q s c :=
  gaussianCellMass_nonneg n _ hs c

theorem referenceMass_le_one (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : ℝ} (hs : 0 < s) (c : Announcement n q) : referenceMass n hn q s c ≤ 1 :=
  gaussianCellMass_le_one n (measurable_canonicalAnnounce n hn q) hs c

theorem sum_referenceMass (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : ℝ} (hs : 0 < s) : ∑ c, referenceMass n hn q s c = 1 :=
  sum_gaussianCellMass n (measurable_canonicalAnnounce n hn q) hs

theorem measurable_referenceMass (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (c : Announcement n q) : Measurable (fun s => referenceMass n hn q s c) :=
  measurable_gaussianCellMass n (measurable_canonicalAnnounce n hn q) c

theorem measurable_referenceMass_comp {L : Type*} [MeasurableSpace L]
    (n : ℕ) (hn : 4 ∣ n) (q : Quantization) {width : L → ℝ}
    (hw : Measurable width) (c : Announcement n q) :
    Measurable (fun l => referenceMass n hn q (width l) c) :=
  (measurable_referenceMass n hn q c).comp hw

/-- Real orthogonal transport of the normalized direction away from the
explicit zero-radius exception. No all-input default equality is claimed. -/
theorem direction_isometry_of_ne_zero (e : Block ≃ₗᵢ[ℝ] Block)
    {y : Block} (hy : y ≠ 0) : direction (e y) = e (direction y) := by
  have he : e y ≠ 0 := by
    intro h
    apply hy
    apply e.injective
    simpa only [map_zero] using h
  simp only [direction, if_neg hy, if_neg he, e.norm_map, map_smul]

/-- Bob's actual coefficient vector is the fixed-target real isometry of
his prescribed unit direction. -/
theorem blockAlpha_eq_fixedTargetIsometry (z : TargetBits) (y : Block) :
    blockAlpha z y = fixedTargetIsometry z (direction y) := by
  rw [fixedTargetIsometry_apply]
  exact alpha_eq_fixedTarget _ _

/-- Equality of the literal finite announcements after fixed-target
orthogonal transport; only the zero-radius default is excluded here. -/
theorem blockAnnouncement_eq_canonical (q : Quantization) (z : TargetBits)
    {y : Block} (hy : y ≠ 0) :
    blockAnnouncement q z y = canonicalBlockAnnouncement q (fixedTargetIsometry z y) := by
  have hα : blockAlpha z y = direction (fixedTargetIsometry z y) := by
    rw [direction_isometry_of_ne_zero (fixedTargetIsometry z) hy]
    exact blockAlpha_eq_fixedTargetIsometry z y
  apply Prod.ext
  · apply Subtype.ext
    change q.radialIndex ‖y‖ = q.radialIndex ‖fixedTargetIsometry z y‖
    rw [(fixedTargetIsometry z).norm_map]
  · funext i
    apply Subtype.ext
    change q.coefficientIndex (blockAlpha z y i) =
      q.coefficientIndex (direction (fixedTargetIsometry z y) i)
    rw [hα]

/-- The actual fixed-target blockwise orthogonal map on the original record. -/
def reconciliationIsometry (n : ℕ) (hn : 4 ∣ n) (z : RawTargets n) :
    Outcome n ≃ₗᵢ[ℝ] Outcome n :=
  blockDiagonalIsometry n hn (fun b => fixedTargetIsometry (z b))

/-- The literal all-input channel has the canonical transported cells almost
everywhere. Zero defaults are preserved pointwise and discarded only in this
Lebesgue-null equality used for the Gaussian reference. -/
theorem announce_eq_canonical_ae (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (z : RawTargets n) :
    announce n hn q z =ᵐ[volume] canonicalAnnounce n hn q ∘ reconciliationIsometry n hn z := by
  filter_upwards [blocks_ne_zero_ae n hn] with y hy
  funext b
  change blockAnnouncement q (z b) (blockCoordinates n hn y b) =
    canonicalBlockAnnouncement q
      (blockCoordinates n hn (reconciliationIsometry n hn z y) b)
  rw [reconciliationIsometry, blockDiagonalIsometry_block]
  exact blockAnnouncement_eq_canonical q (z b) (hy b)

/-- Actual finite announcement cell masses have one target-independent
Gaussian reference law, proved by real orthogonal changes of variables. -/
theorem gaussianCellMass_announce (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (z : RawTargets n) (s : ℝ) (c : Announcement n q) :
    gaussianCellMass n (announce n hn q z) s c = referenceMass n hn q s c :=
  gaussianCellMass_of_ae_isometry n (reconciliationIsometry n hn z)
    (announce_eq_canonical_ae n hn q z) s c

/-- The actual reference product-law identity on every finite `(Z,C0)` cell.
The exponent is exactly `2*n`, not the number of blocks or optical modes. -/
theorem actual_reference_cell (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (s : ℝ) (z : RawTargets n) (c : Announcement n q) :
    uniformTargetCellMass n (announce n hn q) s z c =
      ((2 : ℝ) ^ (2 * n))⁻¹ * referenceMass n hn q s c := by
  unfold uniformTargetCellMass
  rw [gaussianCellMass_announce, rawTargets_card n hn]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- Fully instantiated finite reference-law identity and normalization for
every positive Gaussian width. No Gaussianity hypothesis is imposed on a
real attack; this theorem concerns the explicit Gaussian reference only. -/
theorem actual_reference_law (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : ℝ} (hs : 0 < s) :
    (∀ z c, uniformTargetCellMass n (announce n hn q) s z c =
      ((2 : ℝ) ^ (2 * n))⁻¹ * referenceMass n hn q s c) ∧
    (∑ c, referenceMass n hn q s c = 1) ∧
    (∀ c, 0 ≤ referenceMass n hn q s c) :=
  ⟨actual_reference_cell n hn q s, sum_referenceMass n hn q hs,
    referenceMass_nonneg n hn q hs⟩

end CVQKD.Parallel.Reconciliation
