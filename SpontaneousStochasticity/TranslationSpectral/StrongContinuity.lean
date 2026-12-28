module

public import SpontaneousStochasticity.TranslationSpectral.Action
import SpontaneousStochasticity.TranslationSpectral.ContinuousCylinderDensity
import Algsuperdiff.Assumptions.ShellField.TranslationAction
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong continuity of the unitary shifts

Bounded continuous functions of finitely many shell values have continuous
orbits by dominated convergence. Density extends continuity to every L²
vector because the shifts are isometries.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem continuous_shellFiniteEval_translate (s : Finset (ℤ × Vec d))
    (j : ShellSequence d) :
    Continuous (fun x : Vec d => shellFiniteEval s (ShellField.translateSequence x j)) := by
  apply continuous_pi
  intro p
  have hp : Continuous (fun x : Vec d => p.1.2 + x) :=
    continuous_const.add continuous_id
  rw [show (fun x : Vec d => shellFiniteEval s (ShellField.translateSequence x j) p) =
      fun x => j p.1.1 (p.1.2 + x) by
    funext x
    exact ShellField.translate_apply x (j p.1.1) p.1.2]
  exact (ShellField.valuePath (j p.1.1)).continuous.comp hp

private theorem continuous_shellTranslation_of_ae_cylinder (hP : ShellLaw d gamma cstar P)
    (s : Finset (ℤ × Vec d)) (g : (s → Mat d) →ᵇ ℂ) (f : Lp ℂ 2 P.toMeasure)
    (hf : (f : ShellSequence d → ℂ) =ᵐ[P.toMeasure] g ∘ shellFiniteEval s) :
    Continuous (fun x : Vec d => shellTranslation hP x f) := by
  apply continuous_iff_continuousAt.2
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let F (y : Vec d) (j : ShellSequence d) := g (shellFiniteEval s (ShellField.translateSequence y j))
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hF (y : Vec d) : Measurable (F y) :=
    g.continuous.measurable.comp
      ((measurable_shellFiniteEval s).comp (ShellField.measurable_translateSequence y))
  have aeF (y : Vec d) : (shellTranslation hP y f : ShellSequence d → ℂ) =ᵐ[P.toMeasure] F y :=
    (ae_shellTranslation hP y f).trans
      ((Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp hf)
  have he (y : Vec d) :
      ‖shellTranslation hP y f - shellTranslation hP x f‖ =
        (∫ j, ‖F y j - F x j‖ ^ (2 : ℕ) ∂P.toMeasure) ^ (2 : ℝ)⁻¹ := by
    have hsub := (Lp.coeFn_sub (shellTranslation hP y f) (shellTranslation hP x f)).trans
      ((aeF y).sub (aeF x))
    rw [Lp.norm_def, eLpNorm_congr_ae hsub, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        ((hF y).sub (hF x)).aestronglyMeasurable]
    norm_num [Real.rpow_natCast]
  simp_rw [he]
  have hInt : Tendsto (fun y : Vec d => ∫ j, ‖F y j - F x j‖ ^ (2 : ℕ) ∂P.toMeasure)
      (𝓝 x) (𝓝 0) := by
    have hLim := tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝 x) (μ := P.toMeasure) (f := fun _ => (0 : ℝ)) (F := fun y j => ‖F y j - F x j‖ ^ (2 : ℕ))
      (fun _ => (‖g‖ + ‖g‖) ^ (2 : ℕ))
    rw [integral_zero] at hLim
    refine hLim (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
      (integrable_const _) (ae_of_all _ fun j => ?_)
    · exact (((hF y).sub (hF x)).norm.pow_const _).aestronglyMeasurable
    · refine ae_of_all _ fun j => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))) _
    · have hcont : Continuous fun y => ‖F y j - F x j‖ ^ (2 : ℕ) :=
        (((g.continuous.comp (continuous_shellFiniteEval_translate s j)).sub continuous_const).norm).pow _
      simpa only [F, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hcont.tendsto x
  simpa only [Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using
    hInt.rpow_const (p := (2 : ℝ)⁻¹) (Or.inr (by positivity))

/-- Translations on complex L² form a strongly continuous unitary group. -/
theorem continuous_shellTranslation (hP : ShellLaw d gamma cstar P) (f : Lp ℂ 2 P.toMeasure) :
    Continuous (fun x : Vec d => shellTranslation hP x f) := by
  have hc : Continuous (fun p : Lp ℂ 2 P.toMeasure × Vec d => shellTranslation hP p.2 p.1) :=
    continuous_prod_of_dense_continuous_lipschitzWith _ 1 (dense_continuous_shellCylinders P)
      (fun a ⟨s, g, hg⟩ => continuous_shellTranslation_of_ae_cylinder hP s g a hg)
      (fun x => (shellTranslation hP x).isometry.lipschitzWith)
  exact hc.comp (continuous_const.prodMk continuous_id)

/-- Rescaling the spatial displacement preserves strong continuity. -/
theorem continuous_shellTranslation_rescaled (hP : ShellLaw d gamma cstar P)
    (R : ℝ) (f : Lp ℂ 2 P.toMeasure) :
    Continuous (fun x : Vec d => shellTranslation hP (R • x) f) :=
  (continuous_shellTranslation hP f).comp (continuous_id.const_smul R)

end SpontaneousStochasticity.TranslationSpectral
