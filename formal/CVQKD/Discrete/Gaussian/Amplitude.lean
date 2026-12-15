import CVQKD.Discrete.Matching.Support
import CVQKD.Components.MarginalFields
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components
  CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Linear map from Eve to the conjugate occupation coordinates of Alice.
The order of the inner product matters for complex columns. -/
def columns (ψ : EveSpace (Occupation M) E) (u : E) : Space M := by
  refine ⟨fun d => inner ℂ (ψ d) u, memℓp_gen ?_⟩
  have hs : Summable (fun d => ‖ψ d‖ ^ 2) := by
    simpa using (lp.memℓp ψ).summable (by norm_num)
  have hd (d : Occupation M) : ‖inner ℂ (ψ d) u‖ ^ 2 ≤ ‖ψ d‖ ^ 2 * ‖u‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (ψ d) u) 2
  simpa using (hs.mul_right (‖u‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hd

omit [CompleteSpace E] in
theorem columns_bound (ψ : EveSpace (Occupation M) E) (u : E) :
    ‖columns ψ u‖ ≤ ‖ψ‖ * ‖u‖ := by
  have hs : Summable (fun d => ‖ψ d‖ ^ 2) := by
    simpa using (lp.memℓp ψ).summable (by norm_num)
  have hc : Summable (fun d => ‖columns ψ u d‖ ^ 2) := by
    simpa using (lp.memℓp (columns ψ u)).summable (by norm_num)
  have hn : ‖columns ψ u‖ ^ 2 = ∑' d, ‖columns ψ u d‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (columns ψ u)
  have hp : ‖ψ‖ ^ 2 = ∑' d, ‖ψ d‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
  apply le_of_sq_le_sq _ (by positivity)
  rw [hn,mul_pow,hp,← tsum_mul_right]
  apply hc.tsum_le_tsum _ (hs.mul_right _)
  intro d
  change ‖inner ℂ (ψ d) u‖ ^ 2 ≤ _
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (ψ d) u) 2

def columnAdjoint (ψ : EveSpace (Occupation M) E) : E →L[ℂ] Space M :=
  LinearMap.mkContinuous
    { toFun := columns ψ
      map_add' := by
        intro u v
        ext d
        exact inner_add_right _ _ _
      map_smul' := by
        intro c u
        ext d
        exact inner_smul_right _ _ _ }
    ‖ψ‖ (columns_bound ψ)

def amplitude (ψ : EveSpace (Occupation M) E) : Space M →L[ℂ] E :=
  adjoint (columnAdjoint ψ)

theorem amplitude_adjoint (ψ : EveSpace (Occupation M) E) (u : E) (d : Occupation M) :
    adjoint (amplitude ψ) u d = inner ℂ (ψ d) u := by
  rw [amplitude,adjoint_adjoint]
  rfl

theorem amplitude_ket [Fintype M] (ψ : EveSpace (Occupation M) E) (d : Occupation M) :
    amplitude ψ (occupationKet d) = ψ d := by
  apply ext_inner_right ℂ
  intro u
  rw [← adjoint_inner_right]
  change inner ℂ (lp.single 2 d 1) _ = _
  rw [lp.inner_single_left]
  simp [amplitude_adjoint]

theorem amplitude_density [Fintype M] [SeparableSpace E] (ψ : EveSpace (Occupation M) E) :
    operator (pureEveMarginal ψ) = (amplitude ψ) ∘L adjoint (amplitude ψ) := by
  ext u
  apply ext_inner_left ℂ
  intro v
  rw [pureEveMarginal_inner,comp_apply,← adjoint_inner_left,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro d
  simp only [eveCoordinate_apply,amplitude_adjoint,RCLike.inner_apply,inner_conj_symm]
  ring

end CVQKD.Discrete
