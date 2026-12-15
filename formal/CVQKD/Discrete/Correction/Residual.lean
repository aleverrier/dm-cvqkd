import CVQKD.Discrete.Correction.Shift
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

theorem shift_norms {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb' : b < 1)
    (w : ℂ) :
    let u := ‖w‖^2
    let D := modeGap a b u
    ‖1-conj w * optShift a b w‖^2 = ((1-a)*(1-u)/D)^2 ∧
    ‖optShift a b w - w‖^2 = u * (a*(1-b)*(1-u)/D)^2 := by
  intro u D
  have hp : 0 < D := modeGap_pos ha ha' hb' (sq_nonneg ‖w‖)
  have he : 1 - u*((1-a*b)/D) = (1-a)*(1-u)/D := by
    field_simp
    unfold D modeGap
    ring
  have he' : (1-a*b)/D - 1 = a*(1-b)*(1-u)/D := by
    field_simp
    unfold D modeGap
    ring
  have hu : conj w*w = (u:ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  constructor
  · rw [← he,optShift,← mul_assoc,hu,← Complex.ofReal_mul,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · have hs : optShift a b w - w = w * ((↑((1-a*b)/D) : ℂ) - 1) := by
      rw [mul_sub,mul_one]; rfl
    rw [hs, ← he', ← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]

def raisedFirst (a x : ℝ) := (a^(1-x)/(1-a^(1-x))) * (1-a)^2
def raisedSecond (b x : ℝ) := (1/(1-b^(1-x))) * (1-b)^2

theorem shifted_residual {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb' : b < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (x : ℝ) :
    let u := ‖w‖^2
    let D := modeGap a b u
    residualVariance (a^(1-x)) (b^(1-x)) w (optShift a b w) =
      1 + (raisedFirst a x + a^2*u*raisedSecond b x)*(1-u)/D^2 := by
  intro u D
  have hh : 0 < 1-u := by unfold u; nlinarith [norm_nonneg w]
  obtain ⟨hl,hr⟩ := shift_norms ha ha' hb' w
  rw [residualVariance,hl,hr,raisedFirst,raisedSecond]
  dsimp only [D,u] at *
  simp only [div_eq_mul_inv, mul_pow, inv_pow]
  field_simp [hh.ne']

end CVQKD.Discrete
