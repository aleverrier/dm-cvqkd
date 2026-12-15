import CVQKD.Parallel.ClippingAssembly.ClippingAlgebra
import CVQKD.Parallel.ClippingAssembly.JointFields

/-! Joint variable-threshold functional-calculus regularity on positive
normalized states. Thresholds range over the open positive half-line;
continuity is local there and no uniform positive lower bound is used.
The final statements use the literal clipping scalar expressions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory Filter TopologicalSpace UniformOnFun
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compact-band CFC continuity with a variable scalar family. The family
is only required to be continuous at positive thresholds. -/
theorem continuousOn_threshold_cfc (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) 1 => f p.1 p.2))
    (hfc : ∀ a : Set.Ioi (0 : ℝ), Continuous (f a)) :
    ContinuousOn (fun p : ℝ × (H →L[ℂ] H) => cfc (f p.1) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : H →L[ℂ] H) 1) := by
  have hu : Continuous (fun a : Set.Ioi (0 : ℝ) => ofFun {Set.Icc (0 : ℝ) 1} (f a)) := by
    apply (ContinuousOn.continuous_domRestrict_iff_continuous_uniformOnFun
      (fun a : Set.Ioi (0 : ℝ) => (hfc a).continuousOn)).mp
    exact ContinuousMap.continuous_of_continuous_uncurry _ hf
  apply continuousOn_iff_continuous_domRestrict.mpr
  let S := Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : H →L[ℂ] H) 1
  have ha : Continuous (fun p : S => (⟨p.1.1, p.2.1⟩ : Set.Ioi (0 : ℝ))) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hT : Continuous (fun p : S => p.1.2) := continuous_snd.comp continuous_subtype_val
  have hm := (hu.comp ha).prodMk hT
  exact (continuousOn_cfc_setProd (A := H →L[ℂ] H) (s := Set.Icc (0 : ℝ) 1)
    isCompact_Icc).comp_continuous hm (fun p =>
      ⟨(hfc ⟨p.1.1,p.2.1⟩).continuousOn, IsSelfAdjoint.of_nonneg p.2.2.1,
        positiveContraction_spectrum p.2.2.1 p.2.2.2⟩)

/-- Literal lower-clipping CFC is jointly continuous on positive thresholds
and the normalized-state operator band. -/
theorem continuousOn_clipping_F :
    ContinuousOn (fun p : ℝ × (H →L[ℂ] H) =>
      cfc (fun x : ℝ => Real.sqrt (min 1 (x / p.1))) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : H →L[ℂ] H) 1) := by
  apply continuousOn_threshold_cfc (fun a x : ℝ => Real.sqrt (min 1 (x / a)))
  · apply Continuous.sqrt
    apply Continuous.min continuous_const
    exact (continuous_subtype_val.comp continuous_snd).div
      (continuous_subtype_val.comp continuous_fst) (fun p => ne_of_gt p.1.2)
  · exact fun a => clipping_f_continuous a

/-- Literal upper-clipping CFC; beta need not be at most one. -/
theorem continuousOn_clipping_G :
    ContinuousOn (fun p : ℝ × (H →L[ℂ] H) =>
      cfc (fun x : ℝ => Real.sqrt (p.1 / max p.1 x)) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : H →L[ℂ] H) 1) := by
  apply continuousOn_threshold_cfc (fun b x : ℝ => Real.sqrt (b / max b x))
  · apply Continuous.sqrt
    exact (continuous_subtype_val.comp continuous_fst).div
      ((continuous_subtype_val.comp continuous_fst).max (continuous_subtype_val.comp continuous_snd))
      (fun p => ne_of_gt (lt_of_lt_of_le p.1.2 (le_max_left _ _)))
  · exact fun a => clipping_g_continuous a.2

/-- Literal reference-sandwich CFC is also locally continuous for alpha>0,
even though its norm has no uniform global bound. -/
theorem continuousOn_clipping_h :
    ContinuousOn (fun p : ℝ × (H →L[ℂ] H) =>
      cfc (fun x : ℝ => 1 / Real.sqrt (max p.1 x)) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : H →L[ℂ] H) 1) := by
  apply continuousOn_threshold_cfc (fun a x : ℝ => 1 / Real.sqrt (max a x))
  · exact continuous_const.div
      (((continuous_subtype_val.comp continuous_fst).max
        (continuous_subtype_val.comp continuous_snd)).sqrt)
      (fun p => (Real.sqrt_pos.2 (lt_of_lt_of_le p.1.2 (le_max_left _ _))).ne')
  · exact fun a => clipping_h_continuous a.2

section Measurable
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Continuous-on-domain composition in operator norm, with an explicit
measurable representative taking values in the domain. Exceptional values
are not treated as valid states or positive thresholds. -/
theorem thresholdField_measurable {φ : ℝ × (H →L[ℂ] H) → H →L[ℂ] H}
    (hφ : ContinuousOn φ (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : H →L[ℂ] H) 1))
    {a : X → ℝ} {T : X → H →L[ℂ] H}
    (ha : AEStronglyMeasurable a μ) (hT : AEStronglyMeasurable T μ)
    (ha0 : ∀ᵐ x ∂μ, 0 < a x) (hband : ∀ᵐ x ∂μ, T x ∈ Set.Icc 0 1) :
    AEStronglyMeasurable (fun x => φ (a x,T x)) μ := by
  borelize (H →L[ℂ] H)
  let S := Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : H →L[ℂ] H) 1
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Icc
  have hne : S.Nonempty := ⟨(1,0), by simp [S]⟩
  obtain ⟨g, hg, hgS, heq⟩ := (ha.prodMk hT).exists_stronglyMeasurable_range_subset hS hne
    ((ha0.and hband).mono fun _ hx => hx)
  have hgm : AEStronglyMeasurable (fun x => (⟨g x,hgS x⟩ : S)) μ :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp hg.aestronglyMeasurable
  have hc : Continuous (fun p : S => φ p) := continuousOn_iff_continuous_domRestrict.mp hφ
  apply (hc.comp_aestronglyMeasurable hgm).congr
  exact heq.mono fun _ hx => congrArg φ hx.symm

/-- Joint threshold-F regularity on a trace-norm measurable normalized
state field, even without completeness of the trace-class subtype. -/
theorem clipping_F_measurable {a : X → ℝ} {T : X → HermitianTC H}
    (ha : AEStronglyMeasurable a μ) (hT : AEStronglyMeasurable T μ)
    (ha0 : ∀ᵐ x ∂μ, 0 < a x)
    (hp : ∀ᵐ x ∂μ, Positive (T x)) (ht : ∀ᵐ x ∂μ, realTrace (T x) = 1) :
    AEStronglyMeasurable (fun x => cfc (fun u : ℝ => Real.sqrt (min 1 (u / a x))) (operator (T x))) μ :=
  thresholdField_measurable continuousOn_clipping_F ha
    (operatorCLM.continuous.comp_aestronglyMeasurable hT) ha0
    ((hp.and ht).mono fun _ hx => normalized_operator_mem_Icc hx.1 hx.2)

theorem clipping_G_measurable {b : X → ℝ} {T : X → HermitianTC H}
    (hb : AEStronglyMeasurable b μ) (hT : AEStronglyMeasurable T μ)
    (hb0 : ∀ᵐ x ∂μ, 0 < b x)
    (hp : ∀ᵐ x ∂μ, Positive (T x)) (ht : ∀ᵐ x ∂μ, realTrace (T x) = 1) :
    AEStronglyMeasurable (fun x => cfc (fun u : ℝ => Real.sqrt (b x / max (b x) u)) (operator (T x))) μ :=
  thresholdField_measurable continuousOn_clipping_G hb
    (operatorCLM.continuous.comp_aestronglyMeasurable hT) hb0
    ((hp.and ht).mono fun _ hx => normalized_operator_mem_Icc hx.1 hx.2)

theorem clipping_h_measurable {a : X → ℝ} {T : X → HermitianTC H}
    (ha : AEStronglyMeasurable a μ) (hT : AEStronglyMeasurable T μ)
    (ha0 : ∀ᵐ x ∂μ, 0 < a x)
    (hp : ∀ᵐ x ∂μ, Positive (T x)) (ht : ∀ᵐ x ∂μ, realTrace (T x) = 1) :
    AEStronglyMeasurable (fun x => cfc (fun u : ℝ => 1 / Real.sqrt (max (a x) u)) (operator (T x))) μ :=
  thresholdField_measurable continuousOn_clipping_h ha
    (operatorCLM.continuous.comp_aestronglyMeasurable hT) ha0
    ((hp.and ht).mono fun _ hx => normalized_operator_mem_Icc hx.1 hx.2)

/-- Literal J is strongly measurable in the genuine trace norm, not just
in the weaker ambient operator norm. -/
theorem clipping_J_measurable {a : X → ℝ} {T : X → HermitianTC H}
    (ha : AEStronglyMeasurable a μ) (hT : AEStronglyMeasurable T μ)
    (ha0 : ∀ᵐ x ∂μ, 0 < a x)
    (hp : ∀ᵐ x ∂μ, Positive (T x)) (ht : ∀ᵐ x ∂μ, realTrace (T x) = 1) :
    AEStronglyMeasurable (fun x =>
      sandwichMap (cfc (fun u : ℝ => 1 / Real.sqrt (max (a x) u)) (operator (T x))) (T x)) μ :=
  sandwichField_measurable (clipping_h_measurable ha hT ha0 hp ht) hT

theorem clipping_reference_measurable {a : X → ℝ} {T : X → HermitianTC H}
    (ha : AEStronglyMeasurable a μ) (hT : AEStronglyMeasurable T μ)
    (ha0 : ∀ᵐ x ∂μ, 0 < a x)
    (hp : ∀ᵐ x ∂μ, Positive (T x)) (ht : ∀ᵐ x ∂μ, realTrace (T x) = 1) :
    AEStronglyMeasurable (fun x => reference
      (sandwichMap (cfc (fun u : ℝ => 1 / Real.sqrt (max (a x) u)) (operator (T x))) (T x))) μ :=
  reference_measurable (clipping_J_measurable ha hT ha0 hp ht)

end Measurable
end CVQKD.Parallel.ClippingAssembly
