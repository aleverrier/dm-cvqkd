import CVQKD.TraceClass.TraceNormApproximation
import CVQKD.TraceClass.TraceNormFinite

/-! The Hermitian trace norm is exactly the supremum of the ordinary matrix
trace norms of all finite orthonormal compressions. The ambient Hilbert space
is arbitrary and complete; no finite-dimensional or separability assumption is
made. The proof uses finite square-root-column approximation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

@[simp] theorem sandwichMap_rankOneHermitian (A : H →L[ℂ] G) (x : H) :
    sandwichMap A (rankOneHermitian x) = rankOneHermitian (A x) := by
  apply operator_injective
  exact congrArg (fun T : TC G => T.val) (crossMap_rankOne A A x x)

@[simp] theorem sandwichMap_adjoint_isometry (J : H →ₗᵢ[ℂ] G) (T : HermitianTC H) :
    sandwichMap J.toContinuousLinearMap.adjoint
      (sandwichMap J.toContinuousLinearMap T) = T := by
  apply operator_injective
  simp only [sandwichMap_operator, sandwich, adjoint_adjoint]
  change (J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap) ∘L operator T ∘L
    (J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap) = operator T
  rw [J.adjoint_comp_self]
  ext x
  rfl

omit [CompleteSpace H] in
/-- Every finite collection of vectors belongs to one finite isometric image. -/
theorem exists_finiteIsometry_containing (s : Finset H) :
    ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H),
      ∀ x ∈ s, ∃ y, J y = x := by
  classical
  let V := Submodule.span ℂ (s : Set H)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ s.finite_toSet
  let b := stdOrthonormalBasis ℂ V
  let J := V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨Module.finrank ℂ V, J, ?_⟩
  intro x hx
  let v : V := ⟨x, Submodule.subset_span hx⟩
  refine ⟨b.repr v, ?_⟩
  change (b.repr.symm (b.repr v) : H) = x
  rw [b.repr.symm_apply_apply]

/-- Finite isometric images are dense in the actual Hermitian trace norm. -/
theorem exists_finiteImage_approx (T : HermitianTC H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H)
      (S : HermitianTC (EuclideanSpace ℂ (Fin m))),
      ‖T - sandwichMap J.toContinuousLinearMap S‖ < ε := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  obtain ⟨A, B, hA, hB, hT⟩ := positive_decomposition T
  obtain ⟨s, hs⟩ := exists_columnApprox b hA (half_pos hε)
  obtain ⟨t, ht⟩ := exists_columnApprox b hB (half_pos hε)
  let v := fun i => CFC.sqrt (operator A) (b i)
  let w := fun i => CFC.sqrt (operator B) (b i)
  obtain ⟨m, J, hJ⟩ := exists_finiteIsometry_containing (s.image v ∪ t.image w)
  have hv : ∀ i ∈ s, ∃ y, J y = v i := by
    intro i hi
    exact hJ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hw : ∀ i ∈ t, ∃ y, J y = w i := by
    intro i hi
    exact hJ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  let R := columnApprox b A s - columnApprox b B t
  have hfix : sandwichMap J.toContinuousLinearMap
      (sandwichMap J.toContinuousLinearMap.adjoint R) = R := by
    dsimp [R, columnApprox]
    simp only [map_sub, map_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨y, hy⟩ := hv i hi
      change sandwichMap J.toContinuousLinearMap
        (sandwichMap J.toContinuousLinearMap.adjoint (rankOneHermitian (v i))) =
          rankOneHermitian (v i)
      rw [← hy]
      have hr := sandwichMap_rankOneHermitian J.toContinuousLinearMap y
      change sandwichMap J.toContinuousLinearMap (rankOneHermitian y) =
        rankOneHermitian (J y) at hr
      rw [← hr, sandwichMap_adjoint_isometry]
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨y, hy⟩ := hw i hi
      change sandwichMap J.toContinuousLinearMap
        (sandwichMap J.toContinuousLinearMap.adjoint (rankOneHermitian (w i))) =
          rankOneHermitian (w i)
      rw [← hy]
      have hr := sandwichMap_rankOneHermitian J.toContinuousLinearMap y
      change sandwichMap J.toContinuousLinearMap (rankOneHermitian y) =
        rankOneHermitian (J y) at hr
      rw [← hr, sandwichMap_adjoint_isometry]
  refine ⟨m, J, sandwichMap J.toContinuousLinearMap.adjoint R, ?_⟩
  rw [hfix, hT]
  have heq : A - B - R = (A - columnApprox b A s) - (B - columnApprox b B t) := by
    dsimp [R]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- Compression into a finite orthonormal coordinate system. -/
def compressedMatrix {m : ℕ} (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H)
    (T : HermitianTC H) : Matrix (Fin m) (Fin m) ℂ :=
  matrixOf (sandwichMap J.toContinuousLinearMap.adjoint T)

theorem compressedMatrix_traceNorm_le {m : ℕ}
    (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H) (T : HermitianTC H) :
    (compressedMatrix J T).traceNorm ≤ ‖T‖ := by
  rw [compressedMatrix, matrixOf_traceNorm]
  exact sandwichMap_contraction _ (by simpa using isometry_norm_le J) T

/-- Finite compressions approach the full trace norm from below. -/
theorem exists_compressedMatrix_traceNorm_gt (T : HermitianTC H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H),
      ‖T‖ - ε < (compressedMatrix J T).traceNorm := by
  obtain ⟨m, J, S, hS⟩ := exists_finiteImage_approx T (half_pos hε)
  refine ⟨m, J, ?_⟩
  rw [compressedMatrix, matrixOf_traceNorm]
  have h₁ : ‖T‖ ≤ ‖T - sandwichMap J.toContinuousLinearMap S‖ + ‖S‖ := by
    simpa only [sandwichMap_isometry_norm, norm_sub_rev, add_comm] using
      norm_le_insert (sandwichMap J.toContinuousLinearMap S) T
  have h₂ : ‖S - sandwichMap J.toContinuousLinearMap.adjoint T‖ < ε / 2 := by
    rw [← sandwichMap_adjoint_isometry J S, ← map_sub]
    apply (sandwichMap_contraction _ (by simpa using isometry_norm_le J) _).trans_lt
    simpa only [norm_sub_rev] using hS
  have h₃ := norm_le_insert (sandwichMap J.toContinuousLinearMap.adjoint T) S
  rw [norm_sub_rev (sandwichMap J.toContinuousLinearMap.adjoint T) S] at h₃
  linarith

/-- Values of all finite orthonormal compression trace norms, including the
zero-dimensional compression. -/
def finiteCompressionNorms (T : HermitianTC H) : Set ℝ :=
  {r | ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H),
    r = (compressedMatrix J T).traceNorm}

theorem finiteCompressionNorms_nonempty (T : HermitianTC H) :
    (finiteCompressionNorms T).Nonempty := by
  obtain ⟨m, J, _⟩ := exists_finiteIsometry_containing (∅ : Finset H)
  exact ⟨_, m, J, rfl⟩

theorem finiteCompressionNorms_bddAbove (T : HermitianTC H) :
    BddAbove (finiteCompressionNorms T) := by
  refine ⟨‖T‖, ?_⟩
  rintro r ⟨m, J, rfl⟩
  exact compressedMatrix_traceNorm_le J T

/-- Exact standard trace norm on every complete complex Hilbert space:
the supremum of finite orthonormal compression matrix trace norms. -/
theorem norm_eq_sSup_finiteCompressionNorms (T : HermitianTC H) :
    ‖T‖ = sSup (finiteCompressionNorms T) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨m, J, hJ⟩ := exists_compressedMatrix_traceNorm_gt T hε
    have h := le_csSup (finiteCompressionNorms_bddAbove T)
      (show (compressedMatrix J T).traceNorm ∈ finiteCompressionNorms T from ⟨m, J, rfl⟩)
    linarith
  · exact csSup_le (finiteCompressionNorms_nonempty T) (fun _ h => by
      obtain ⟨m, J, rfl⟩ := h
      exact compressedMatrix_traceNorm_le J T)

/-- The matrix entries of a compression are the ambient operator's matrix
entries in the isometrically embedded orthonormal coordinates. -/
theorem compressedMatrix_apply {m : ℕ}
    (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H) (T : HermitianTC H) (i j : Fin m) :
    compressedMatrix J T i j =
      inner ℂ (J (EuclideanSpace.basisFun (Fin m) ℂ i))
        (operator T (J (EuclideanSpace.basisFun (Fin m) ℂ j))) := by
  change (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
    (operator (sandwichMap J.toContinuousLinearMap.adjoint T)).toLinearMap) i j = _
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  simp only [OrthonormalBasis.coe_toBasis, coe_coe, sandwichMap_operator,
    sandwich, comp_apply, adjoint_adjoint, adjoint_inner_right]
  rfl

omit [CompleteSpace H] in
/-- Every finite orthonormal frame is represented by a linear isometry from
its Euclidean coordinate space. -/
theorem exists_isometry_of_orthonormal {m : ℕ} {v : Fin m → H}
    (hv : Orthonormal ℂ v) :
    ∃ J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H,
      ∀ i, J (EuclideanSpace.basisFun (Fin m) ℂ i) = v i := by
  let V := Submodule.span ℂ (Set.range v)
  let b₀ := Module.Basis.span hv.linearIndependent
  have hb₀ : Orthonormal ℂ b₀ := by
    convert orthonormal_span hv using 1
    exact funext (Module.Basis.span_apply hv.linearIndependent)
  let b := b₀.toOrthonormalBasis hb₀
  let J := V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨J, ?_⟩
  intro i
  change (b.repr.symm (EuclideanSpace.basisFun (Fin m) ℂ i) : H) = v i
  rw [EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_symm_single]
  change ((b₀.toOrthonormalBasis hb₀) i : H) = v i
  simp only [Module.Basis.coe_toOrthonormalBasis, b₀, Module.Basis.span_apply]

/-- Ordinary matrix trace-norm values in all finite orthonormal frames. -/
def finiteFrameNorms (T : HermitianTC H) : Set ℝ :=
  {r | ∃ (m : ℕ) (v : Fin m → H), Orthonormal ℂ v ∧
    r = Matrix.traceNorm (fun i j : Fin m => inner ℂ (v i) (operator T (v j)))}

theorem finiteFrameNorms_eq_finiteCompressionNorms (T : HermitianTC H) :
    finiteFrameNorms T = finiteCompressionNorms T := by
  ext r
  constructor
  · rintro ⟨m, v, hv, rfl⟩
    obtain ⟨J, hJ⟩ := exists_isometry_of_orthonormal hv
    refine ⟨m, J, ?_⟩
    congr 1
    ext i j
    rw [compressedMatrix_apply, hJ, hJ]
  · rintro ⟨m, J, rfl⟩
    refine ⟨m, fun i => J (EuclideanSpace.basisFun (Fin m) ℂ i),
      (EuclideanSpace.basisFun (Fin m) ℂ).orthonormal.comp_linearIsometry J, ?_⟩
    congr 1
    ext i j
    exact compressedMatrix_apply J T i j

/-- Exact finite-orthonormal-frame characterization of the standard,
unhalved Hermitian trace norm, valid for every complete complex Hilbert space. -/
theorem norm_eq_sSup_finiteFrameNorms (T : HermitianTC H) :
    ‖T‖ = sSup (finiteFrameNorms T) := by
  rw [finiteFrameNorms_eq_finiteCompressionNorms]
  exact norm_eq_sSup_finiteCompressionNorms T

end CVQKD.TraceClass.HermitianTC
