module

public import SpontaneousStochasticity.Compare.Equation
public import SpontaneousStochasticity.Shell.Actions

/-! # The real stationary potential projection and translations -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Homogenization Grad MeasureTheory
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem comparison_translate_add (y z : Vec d) (j : ShellSequence d) :
    ShellField.translateSequence y (ShellField.translateSequence z j) =
      ShellField.translateSequence (y + z) j := by
  funext k
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]

private theorem comparison_translate_zero (j : ShellSequence d) :
    ShellField.translateSequence 0 j = j := by
  funext k
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_zero]

/-- Linear isometric pullback by a sample translation. -/
noncomputable def comparisonPullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hP : ShellLaw d gamma cstar P) (y : Vec d) :
    Lp E p P.toMeasure →ₗᵢ[ℝ] Lp E p P.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ (ShellField.translateSequence y) (Shell.measurePreserving_translate hP y)

theorem ae_comparisonPullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hP : ShellLaw d gamma cstar P) (y : Vec d)
    (f : Lp E p P.toMeasure) :
    (⇑(comparisonPullback hP y f) : ShellSequence d → E) =ᵐ[P.toMeasure]
      f ∘ ShellField.translateSequence y :=
  Lp.coeFn_compMeasurePreserving f (Shell.measurePreserving_translate hP y)

theorem comparisonPullback_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hP : ShellLaw d gamma cstar P) (y : Vec d)
    (f : Lp E p P.toMeasure) :
    comparisonPullback hP y (comparisonPullback hP (-y) f) = f := by
  apply Lp.ext
  filter_upwards [ae_comparisonPullback hP y (comparisonPullback hP (-y) f),
    (Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp
      (ae_comparisonPullback hP (-y) f)] with j h₁ h₂
  rw [h₁]
  simp only [Function.comp_apply] at h₂ ⊢
  rw [h₂, comparison_translate_add, neg_add_cancel, comparison_translate_zero]

private theorem translate_shellSmoothedGradient (y : Vec d)
    (g : ShellSequence d → ℝ) (ψ : Vec d → ℝ) (j : ShellSequence d) :
    shellSmoothedGradient g ψ (ShellField.translateSequence y j) =
      shellSmoothedGradient (g ∘ ShellField.translateSequence y) ψ j := by
  simp only [shellSmoothedGradient, shellKernelAverage, shellRealization, Function.comp_apply,
    comparison_translate_add]
  simp_rw [add_comm y]

private theorem comparisonPullback_mem_potential (hP : ShellLaw d gamma cstar P)
    (y : Vec d) {f : ShellGradientL2 P}
    (hf : f ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    comparisonPullback hP y f ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ := by
  let m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨MeasurableSpace.pi, le_rfl⟩
  let V := (shellPotentialSpace P m).toSubmodule
  let S := Submodule.span ℝ (shellPotentialGenerators P m)
  let T := (comparisonPullback hP y (E := HilbertVec d) (p := 2)).toContinuousLinearMap
  have hspan : S.map T.toLinearMap ≤ V := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.2
    rintro u ⟨g, ψ, B, hg, hB, hψ, hψc, hu⟩
    let g' := g ∘ ShellField.translateSequence y
    have hg' : Measurable g' := hg.comp (ShellField.measurable_translateSequence y)
    have hB' (j : ShellSequence d) : ‖g' j‖ ≤ B := hB _
    have hmem := memLp_shellSmoothedGradient (P := P) hg' hB' (hψ.of_le (by simp)) hψc
    let v := hmem.toLp (shellSmoothedGradient g' ψ)
    have hv : v ∈ V := mem_shellPotentialSpace_generator hg' hB' hψ hψc
    have huv : comparisonPullback hP y u = v := by
      apply Lp.ext
      filter_upwards [ae_comparisonPullback hP y u,
        (Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp hu,
        hmem.coeFn_toLp] with j h₁ h₂ h₃
      rw [h₁, h₂, h₃]
      exact translate_shellSmoothedGradient y g ψ j
    change comparisonPullback hP y u ∈ V
    rwa [huv]
  have hc : S.topologicalClosure.map T.toLinearMap ≤ V :=
    (S.topologicalClosure_map T).trans
      (Submodule.topologicalClosure_minimal _ hspan (shellPotentialSpace P m).isClosed')
  exact hc ⟨f, hf, rfl⟩

/-- The real stationary gradient projection commutes with every spatial shift. -/
theorem comparisonProjection_pullback (hP : ShellLaw d gamma cstar P)
    (y : Vec d) (f : ShellGradientL2 P) :
    comparisonProjection P (comparisonPullback hP y f) =
      comparisonPullback hP y (comparisonProjection P f) := by
  let V := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let T := LinearIsometryEquiv.ofSurjective (comparisonPullback hP y (E := HilbertVec d) (p := 2))
    (fun f => ⟨comparisonPullback hP (-y) f, comparisonPullback_neg hP y f⟩)
  have he : V.map T.toLinearEquiv.toLinearMap = V := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact comparisonPullback_mem_potential hP y hu
    · intro u hu
      exact ⟨comparisonPullback hP (-y) u, comparisonPullback_mem_potential hP (-y) hu,
        comparisonPullback_neg hP y u⟩
  change V.starProjection (T f) = T (V.starProjection f)
  simpa only [he, LinearIsometryEquiv.symm_apply_apply] using
    Submodule.starProjection_map_apply T V (T f)

end SpontaneousStochasticity.Compare
