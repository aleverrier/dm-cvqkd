import CVQKD.Discrete.Protocol.TiltGeometry
import CVQKD.Discrete.Protocol.Density
import CVQKD.Gaussian.RadialTail
import Mathlib.MeasureTheory.Function.Jacobian

/-! Jacobian on the actual matrix space, including the fourth power in
the invariant density. The image may leave the cutoff. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution
  CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

structure OpticalTilt where
  a : ℝ
  h : ℝ
  s : ℝ
  hh : a ^ 2 ≤ h
  hs : 0 ≤ s

variable (T : OpticalTilt)

def OpticalTilt.u := (Real.sqrt (1 + T.s*T.h))⁻¹
def OpticalTilt.v := (Real.sqrt (1 + T.s))⁻¹
def OpticalTilt.J := (1 + T.s*T.h) * (1 + T.s)
def OpticalTilt.F (X : ParameterMatrix) : ParameterMatrix :=
  shifted T.u T.v (↑T.s * ↑T.a) X
def OpticalTilt.D (X : ParameterMatrix) : ℝ :=
  T.J * normalizingDeterminant (T.F X) / normalizingDeterminant X
def OpticalTilt.j (X : ParameterMatrix) : ℝ≥0 := (T.J^2 / T.D X ^ 4).toNNReal
def OpticalTilt.weight (n : ℕ) (X : ParameterMatrix) : ℂ := ↑((Real.sqrt (T.D X))⁻¹ ^ n)

theorem OpticalTilt.left_pos : 0 < 1 + T.s*T.h := by
  have := T.hs
  have := (sq_nonneg _).trans T.hh
  positivity

theorem OpticalTilt.right_pos : 0 < 1 + T.s := by linarith [T.hs]

theorem OpticalTilt.hu : 0 < T.u := inv_pos.mpr (Real.sqrt_pos.mpr T.left_pos)
theorem OpticalTilt.hv : 0 < T.v := inv_pos.mpr (Real.sqrt_pos.mpr T.right_pos)

theorem OpticalTilt.hp : T.u^2 * (1 + T.s*T.h) = 1 := by
  rw [OpticalTilt.u, inv_pow, Real.sq_sqrt T.left_pos.le, inv_mul_cancel₀ T.left_pos.ne']

theorem OpticalTilt.hq : T.v^2 * (1 + T.s) = 1 := by
  rw [OpticalTilt.v, inv_pow, Real.sq_sqrt T.right_pos.le, inv_mul_cancel₀ T.right_pos.ne']

theorem OpticalTilt.J_pos : 0 < T.J := mul_pos T.left_pos T.right_pos

theorem OpticalTilt.J_relation : (T.u*T.v)^2 * T.J = 1 := by
  calc
    _ = (T.u^2*(1+T.s*T.h)) * (T.v^2*(1+T.s)) := by unfold OpticalTilt.J; ring
    _ = _ := by rw [T.hp,T.hq,one_mul]

theorem OpticalTilt.image : MapsTo T.F matrixBall matrixBall := by
  intro X hx
  have ha : ‖(T.a : ℂ)‖^2 ≤ T.h := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact T.hh
  have hi := shifted_in_ball ha T.hs T.hp T.hq X hx
  rw [Complex.conj_ofReal] at hi
  exact hi

def OpticalTilt.derivative : ParameterMatrix →L[ℝ] ParameterMatrix :=
  (matrixSandwichCLM (bank T.u) (bank T.v)).restrictScalars ℝ

theorem OpticalTilt.affine (X : ParameterMatrix) :
    T.F X = T.derivative X + T.derivative (corner (↑T.s * ↑T.a)) :=
  map_add T.derivative _ _

theorem OpticalTilt.continuous : Continuous T.F := by
  simp_rw [funext T.affine]
  exact T.derivative.continuous.add continuous_const

theorem OpticalTilt.det_derivative :
    |T.derivative.det| = (T.u*T.v)^4 := by
  rw [OpticalTilt.derivative, abs_det_matrixSandwichCLM_real, mul_pow]
  simp [bank, Matrix.det_diagonal, Fin.prod_univ_two, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos T.hu, abs_of_pos T.hv]

theorem OpticalTilt.injective : Function.Injective T.F := by
  have hd : T.derivative.det ≠ 0 := by
    have hu := T.hu
    have hv := T.hv
    apply abs_pos.mp
    rw [T.det_derivative]
    positivity
  intro X Y h
  rw [T.affine, T.affine] at h
  exact (T.derivative.toLinearMap.equivOfDetNeZero hd).injective (add_right_cancel h)

theorem OpticalTilt.D_measurable : Measurable T.D :=
  (measurable_const.mul (continuous_normalizingDeterminant.measurable.comp
    T.continuous.measurable)).div continuous_normalizingDeterminant.measurable

theorem OpticalTilt.j_measurable : Measurable T.j :=
  (measurable_const.div (T.D_measurable.pow_const 4)).real_toNNReal

theorem OpticalTilt.D_pos {X : ParameterMatrix} (hx : X ∈ matrixBall) : 0 < T.D X :=
  div_pos (mul_pos T.J_pos (normalizingDeterminant_pos_of_mem (T.image hx)))
    (normalizingDeterminant_pos_of_mem hx)

theorem OpticalTilt.jacobian {X : ParameterMatrix} (hx : X ∈ matrixBall) :
    (T.j X : ℝ) * T.D X^4 = T.J^2 := by
  unfold OpticalTilt.j
  have hd := T.D_pos hx
  rw [Real.coe_toNNReal _ (by positivity), div_mul_cancel₀ _ (by positivity)]

def invariantDensity (n : ℕ) (X : ParameterMatrix) : ℝ≥0∞ :=
  ENNReal.ofReal (CVQKD.Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant X)⁻¹ ^ 4)

theorem OpticalTilt.density {n : ℕ} (hn : 4 ≤ n) {X : ParameterMatrix} (hx : X ∈ matrixBall) :
    invariantDensity n X * (T.j X : ℝ≥0∞) =
      ENNReal.ofReal |T.derivative.det| * invariantDensity n (T.F X) := by
  have hd := T.D_pos hx
  have hj := T.J_pos
  have hr := normalizingDeterminant_pos_of_mem hx
  have hr' := normalizingDeterminant_pos_of_mem (T.image hx)
  have hc := CVQKD.Gaussian.aN_nonneg hn
  have he : |T.derivative.det| = 1 / T.J^2 := by
    rw [T.det_derivative, eq_div_iff (by positivity)]
    calc
      _ = ((T.u*T.v)^2 * T.J)^2 := by ring
      _ = _ := by rw [T.J_relation, one_pow]
  unfold invariantDensity OpticalTilt.j
  rw [he, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold OpticalTilt.D
  field_simp

theorem OpticalTilt.push {n : ℕ} (hn : 4 ≤ n) {S : Set ParameterMatrix}
    (hS : MeasurableSet S) (hin : S ⊆ matrixBall) :
    (((manuscriptMeasure n).restrict S).withDensity
      (fun X => (T.j X : ℝ≥0∞))).map T.F ≤ manuscriptMeasure n := by
  change ((((volume.restrict matrixBall).withDensity (invariantDensity n)).restrict S).withDensity
    (fun X => (T.j X : ℝ≥0∞))).map T.F ≤ (volume.restrict matrixBall).withDensity (invariantDensity n)
  rw [restrict_withDensity hS, Measure.restrict_restrict_of_subset hin]
  have hf := T.continuous.measurable
  have hr : Measurable (invariantDensity n) :=
    (measurable_const.mul (continuous_normalizingDeterminant.measurable.inv.pow_const 4)).ennreal_ofReal
  have hw : Measurable (fun x => (T.j x : ℝ≥0∞)) := T.j_measurable.coe_nnreal_ennreal
  refine Measure.le_iff.mpr fun A hA => ?_
  have hset : MeasurableSet (T.F ⁻¹' A ∩ S) := (hf hA).inter hS
  have hder : ∀ X ∈ T.F ⁻¹' A ∩ S, HasFDerivWithinAt T.F T.derivative (T.F ⁻¹' A ∩ S) X := by
    intro X _
    apply HasFDerivAt.hasFDerivWithinAt
    rw [funext T.affine]
    exact T.derivative.hasFDerivAt.add_const _
  have hvol := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (f := T.F) (f' := fun _ => T.derivative) volume hset hder T.injective.injOn (invariantDensity n)
  rw [← withDensity_mul _ hr hw, Measure.map_apply hf hA, withDensity_apply _ (hf hA),
    withDensity_apply _ hA, Measure.restrict_restrict (hf hA), Measure.restrict_restrict hA]
  refine le_trans (le_of_eq (Eq.trans (setLIntegral_congr_fun hset ?_) hvol.symm)) ?_
  · intro X hX
    exact T.density hn (hin hX.2)
  · apply lintegral_mono_set
    rintro _ ⟨X,hX,rfl⟩
    exact ⟨hX.1, T.image (hin hX.2)⟩

end CVQKD.Discrete
