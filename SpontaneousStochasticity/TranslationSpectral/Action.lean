module

public import SpontaneousStochasticity.Shell.Actions
public import Mathlib.MeasureTheory.Function.L2Space
import Algsuperdiff.Assumptions.ShellField.TranslationAction

/-! # The unitary shell translation action

The action on complex L² is pullback along the measure-preserving sample shift.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem translateSequence_zero :
    ShellField.translateSequence (0 : Vec d) = id := by
  funext j n
  exact ShellField.translate_zero (j n)

private theorem translateSequence_comp (x y : Vec d) :
    ShellField.translateSequence y ∘ ShellField.translateSequence x =
      ShellField.translateSequence (x + y) := by
  funext j n
  apply ShellField.ext
  intro z
  simp only [Function.comp_apply, ShellField.translateSequence_apply,
    ShellField.translate_apply, add_left_comm, add_comm x y, add_assoc]

private noncomputable def shellPullback (hP : ShellLaw d gamma cstar P) (x : Vec d) :
    Lp ℂ 2 P.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 P.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ (ShellField.translateSequence x)
    (Shell.measurePreserving_translate hP x)

private theorem shellPullback_zero (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) : shellPullback hP 0 f = f := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving f (Shell.measurePreserving_translate hP 0)).trans
    (Filter.Eventually.of_forall fun j => by rw [Function.comp_apply, translateSequence_zero]; rfl)

private theorem shellPullback_add (hP : ShellLaw d gamma cstar P) (x y : Vec d)
    (f : Lp ℂ 2 P.toMeasure) : shellPullback hP (x + y) f =
      shellPullback hP x (shellPullback hP y f) := by
  let hx := Shell.measurePreserving_translate hP x
  let hy := Shell.measurePreserving_translate hP y
  let hz := Shell.measurePreserving_translate hP (x + y)
  change Lp.compMeasurePreserving _ hz f =
    Lp.compMeasurePreserving _ hx (Lp.compMeasurePreserving _ hy f)
  refine Eq.trans (Lp.ext ?_) (Lp.compMeasurePreserving_comp_apply f hy hx)
  filter_upwards [Lp.coeFn_compMeasurePreserving f hz,
    Lp.coeFn_compMeasurePreserving f (hy.comp hx)] with j h₁ h₂
  rw [h₁, h₂, translateSequence_comp]

/-- Pullback by the sample translation on complex L², as a unitary equivalence. -/
noncomputable def shellTranslation (hP : ShellLaw d gamma cstar P) (x : Vec d) :
    Lp ℂ 2 P.toMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 P.toMeasure :=
  LinearIsometryEquiv.ofSurjective (shellPullback hP x) fun f =>
    ⟨shellPullback hP (-x) f, by rw [← shellPullback_add, add_neg_cancel, shellPullback_zero]⟩

/-- On representatives the unitary is composition with the sample shift. -/
theorem ae_shellTranslation (hP : ShellLaw d gamma cstar P) (x : Vec d)
    (f : Lp ℂ 2 P.toMeasure) :
    (shellTranslation hP x f : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      f ∘ ShellField.translateSequence x := by
  unfold shellTranslation
  exact Lp.coeFn_compMeasurePreserving f (Shell.measurePreserving_translate hP x)

/-- Zero displacement acts as the identity. -/
theorem shellTranslation_zero (hP : ShellLaw d gamma cstar P) (f : Lp ℂ 2 P.toMeasure) :
    shellTranslation hP 0 f = f := by
  unfold shellTranslation
  exact shellPullback_zero hP f

/-- Addition of displacements acts by composition. -/
theorem shellTranslation_add (hP : ShellLaw d gamma cstar P) (x y : Vec d)
    (f : Lp ℂ 2 P.toMeasure) :
    shellTranslation hP (x + y) f = shellTranslation hP x (shellTranslation hP y f) := by
  unfold shellTranslation
  exact shellPullback_add hP x y f

end SpontaneousStochasticity.TranslationSpectral
