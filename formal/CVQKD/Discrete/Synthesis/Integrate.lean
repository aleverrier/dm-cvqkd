import CVQKD.Discrete.Synthesis.Family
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

variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

theorem eveBra_fiber {M : Type*} (x : Space M) (B : G →L[ℂ] H)
    (v : EveSpace (Occupation M) G) :
    eveBra x (fiberMap _ B v) = B (eveBra x v) := by
  apply ext_inner_left ℂ
  intro y
  rw [← adjoint_inner_left B,inner_eveBra,inner_eveBra]
  congr 1
  apply lp.ext
  funext d
  rw [eveCoordinate_apply,eveCoordinate_apply,fiberMap_apply,adjoint_inner_left]

theorem radialOperator_pointwise (hn : 0 < n) (g : ArrayCoeff K q) (Λ : ParameterMatrix)
    (x : Joint n (CanonicalCopy n)) :
    radialAmplitude g Λ • fiberMap _ (radialOperator n g Λ) x =
      ∑ i, g i Λ • copyUnit n i.1 i.2 x := by
  apply lp.ext
  funext d
  simp only [lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sum,Finset.sum_apply,copyUnit,fiberMap_apply]
  have he := (radialContraction_spec _ (pairShift_isometry hn) (fun i => g i Λ)).2
  have hh := DFunLike.congr_fun he (x d)
  simp only [smul_apply,radialMatrix,sum_apply] at hh
  exact hh

def radialVector (n : ℕ) (g : ArrayCoeff K q) (Λ : ParameterMatrix) :=
  fiberMap _ (radialOperator n g Λ) (physicalEveEquiv n (normalizedCoherent n Λ))

theorem RadialExpansion.vectors (h : RadialExpansion n η g ψ) (hn : 0 < n) (h1 : η < 1)
    (i : Fin (K+1) × Fin q) :
    Integrable (fun Λ => g i Λ • normalizedCoherent n Λ) (truncatedMeasure n η) :=
  integrable_expansion hn ((ae_restrict_mem (measurableSet_truncatedDomain η)).mono
    (fun _ hx => truncatedDomain_subset_matrixBall h1 hx)) (h.first i)

theorem RadialExpansion.integral (h : RadialExpansion n η g ψ) (hn : 0 < n) (h1 : η < 1)
    (S : Set ParameterMatrix) :
    Integrable (fun Λ => radialAmplitude g Λ • radialVector n g Λ) (truncatedMeasure n η) ∧
    (∫ Λ in S, radialAmplitude g Λ • radialVector n g Λ ∂truncatedMeasure n η) =
      copyPiece n η g S := by
  let B (i : Fin (K+1) × Fin q) :=
    (copyUnit n i.1 i.2).comp (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
  have hc := fun i => (B i).integrable_comp (h.vectors hn h1 i)
  have he (Λ : ParameterMatrix) : radialAmplitude g Λ • radialVector n g Λ =
      ∑ i, B i (g i Λ • normalizedCoherent n Λ) := by
    rw [radialVector,radialOperator_pointwise hn]
    simp only [map_smul]
    rfl
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hc i),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hc i).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  exact (B i).integral_comp_comm (h.vectors hn h1 i).integrableOn

end CVQKD.Discrete
