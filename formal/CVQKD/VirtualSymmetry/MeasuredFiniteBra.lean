import CVQKD.Heterodyne.Bra
import CVQKD.TraceClass.Choi
import CVQKD.Purification.PhysicalOperators
import CVQKD.TraceClass.TraceNormFinite

/-! Exact finite-coordinate contraction of the actual retained optical bra.
All coefficients are literal complex conjugates of the measured vector, and
the output Hilbert space may have arbitrary dimension and operator rank. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne ContinuousLinearMap
variable {I L E : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A bra on the finite first factor, with the whole output factor retained. -/
def finiteBra (x : I → ℂ) : Blocks I E →L[ℂ] E :=
  coord () ∘L liftMatrix (fun (_ : Unit) i => conj (x i))

omit [CompleteSpace E] in
@[simp] theorem finiteBra_apply (x : I → ℂ) (v : Blocks I E) :
    finiteBra x v = ∑ i, conj (x i) • v i := by
  exact liftMatrix_apply (F := E) (fun (_ : Unit) i => conj (x i)) v ()

/-- The exact finite matrix-unit expansion of a measured operator. -/
theorem crossMap_finiteBra (x : I → ℂ) (T : TC (Blocks I E)) :
    crossMap (finiteBra x) (finiteBra x) T =
      ∑ a, ∑ b, (conj (x a) * x b) • block T a b := by
  have h := block_localCross (fun (_ : Unit) i => conj (x i))
    (fun (_ : Unit) i => conj (x i)) T () ()
  change crossMap (coord (I := Unit) (F := E) ()) (coord (I := Unit) (F := E) ())
    (crossMap (liftMatrix (F := E) (fun (_ : Unit) i => conj (x i)))
      (liftMatrix (F := E) (fun (_ : Unit) i => conj (x i))) T) = _ at h
  rw [crossMap_comp] at h
  simpa only [finiteBra, starRingEnd_self_apply] using h

/-- First-factor contraction of an input-first finite matrix. -/
def finiteContraction (x : L → ℂ) (X : Matrix (L × I) (L × I) ℂ) : Matrix I I ℂ :=
  ∑ a, ∑ b, (conj (x a) * x b) • (fun i j => X (a, i) (b, j))

omit [Fintype I] in
/-- An arbitrary complex-linear output map commutes exactly with first-factor
measurement. This is an algebraic identity, not a recovery hypothesis. -/
theorem finiteBra_amplification (x : L → ℂ) (R : Matrix I I ℂ →ₗ[ℂ] TC E)
    (X : Matrix (L × I) (L × I) ℂ) :
    crossMap (finiteBra x) (finiteBra x) (amplification R X) = R (finiteContraction x X) := by
  rw [crossMap_finiteBra]
  simp only [block_amplification, finiteContraction, map_sum, map_smul]

/-- The measured canonical-copy vector in literal occupation coordinates. -/
def contractedVector (x : I → ℂ) (C : Matrix I I ℂ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => ∑ a, conj (x a) * C a i)

@[simp] theorem contractedVector_apply (x : I → ℂ) (C : Matrix I I ℂ) (i : I) :
    contractedVector x C i = ∑ a, conj (x a) * C a i := rfl

/-- Contraction of a vectorized rank one is the rank one of the contracted
copy vector, with no transpose inserted into the output channel. -/
theorem finiteContraction_vecRankOne (x : I → ℂ) (C : Matrix I I ℂ) :
    finiteContraction x (vecRankOne C) =
      Matrix.vecMulVec (contractedVector x C) (star (contractedVector x C)) := by
  ext i j
  simp only [finiteContraction, Matrix.sum_apply, Pi.smul_apply, smul_eq_mul,
    vecRankOne, Matrix.vecMulVec_apply, Pi.star_apply, contractedVector_apply, RCLike.star_def,
    map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The contracted finite matrix is exactly the existing rank-one operator. -/
theorem matrixEquiv_finiteContraction_vecRankOne [DecidableEq I]
    (x : I → ℂ) (C : Matrix I I ℂ) :
    matrixEquiv (finiteContraction x (vecRankOne C)) =
      rankOneTC (contractedVector x C) (contractedVector x C) := by
  apply matrixEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, finiteContraction_vecRankOne]
  change _ = Matrix.toEuclideanLin.symm
    (InnerProductSpace.rankOne ℂ (contractedVector x C) (contractedVector x C)).toLinearMap
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne]

/-- Restricting the actual optical bra to an AB photon cutoff gives exactly
the finite bra with the unchanged optical-vector coefficients. -/
theorem eveBra_cutoffInclude {M : Type*} [Fintype M] [DecidableEq M]
    (K : ℕ) (x : Space M) :
    eveBra (E := E) x ∘L (eveCutoffInclude K).toContinuousLinearMap =
      finiteBra (fun a : CutoffIndex M K => x a.val) := by
  ext v
  change eveBra x (∑ a : CutoffIndex M K, lp.single 2 a.val (v a)) = _
  simp only [map_sum, finiteBra_apply]
  apply Finset.sum_congr rfl
  intro a _
  convert! eveBra_single (E := E) x a.val (v a) using 1
  congr 1
  apply lp.ext
  funext d
  by_cases hd : d = a.val <;> simp [lp.single_apply, hd]

/-- Ordinary full optical measurement of an included finite AB operator. -/
theorem crossMap_eveBra_include {M : Type*} [Fintype M] [DecidableEq M]
    (K : ℕ) (x : Space M) (T : TC (Blocks (CutoffIndex M K) E)) :
    crossMap (eveBra x) (eveBra x) (includeEve K T) =
      crossMap (finiteBra (fun a : CutoffIndex M K => x a.val))
        (finiteBra (fun a : CutoffIndex M K => x a.val)) T := by
  rw [includeEve, crossMap_comp, eveBra_cutoffInclude]

omit [Fintype I] in
/-- Positivity at every ancillary size entails ordinary positivity for a
finite-input channel, retaining the full output Hilbert space. -/
theorem completelyPositive_positive [DecidableEq I]
    (R : Matrix I I ℂ →ₗ[ℂ] TC E) (hR : CompletelyPositive R)
    {X : Matrix I I ℂ} (hX : X.PosSemidef) : (R X).val.IsPositive := by
  have h := hR Unit (fun ab cd : Unit × I => X ab.2 cd.2) (hX.submatrix Prod.snd)
  have hb := h.conj_adjoint (coord (F := E) ())
  change (block (amplification R (fun ab cd : Unit × I => X ab.2 cd.2)) () ()).val.IsPositive at hb
  rwa [block_amplification] at hb

end CVQKD.VirtualSymmetry
