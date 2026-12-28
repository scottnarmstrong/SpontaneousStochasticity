module

public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
public import Algsuperdiff.Frozen.Assumptions.ShellLawJ1
public import Algsuperdiff.Assumptions.ShellField.Actions
import SpontaneousStochasticity.Gaussian.Law.Characterization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Point means and stationarity of the Gaussian zero shell -/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {psi : Vec d → ℝ}

private theorem gaussianZeroShellLaw_characterization (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi (gaussianZeroShellLaw d a psi) := by
  rw [gaussianZeroShellLaw_eq_map hpsi a]
  exact isGaussianZeroShellLaw_map_field hpsi a

/-- At each point, the Gaussian zero shell has an integrable matrix value. -/
theorem integrable_gaussianZeroShellLaw_eval (hpsi : IsShellProfile d psi) (a : ℝ) (x : Vec d) :
    Integrable (fun j : ShellField d => j x) (gaussianZeroShellLaw d a psi).toMeasure := by
  apply Integrable.of_eval
  intro i
  apply Integrable.of_eval
  intro k
  exact ((gaussianZeroShellLaw_characterization hpsi a).gaussian.hasGaussianLaw_eval
    (x, i, k)).integrable

/-- At each point, the matrix expectation of the Gaussian zero shell is zero. -/
theorem integral_gaussianZeroShellLaw_eval (hpsi : IsShellProfile d psi) (a : ℝ) (x : Vec d) :
    ∫ j : ShellField d, j x ∂(gaussianZeroShellLaw d a psi).toMeasure = 0 := by
  let eval (i k : Fin d) : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
    let row : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.proj i
    let entry : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
    entry.comp row
  ext i k
  change eval i k (∫ j : ShellField d, j x ∂(gaussianZeroShellLaw d a psi).toMeasure) = 0
  rw [← (eval i k).integral_comp_comm (integrable_gaussianZeroShellLaw_eval hpsi a x)]
  exact (gaussianZeroShellLaw_characterization hpsi a).mean_zero x i k

private theorem isGaussianZeroShellLaw_map_translate {a : ℝ}
    {mu : ProbabilityMeasure (ShellField d)} (hmu : IsGaussianZeroShellLaw d a psi mu)
    (z : Vec d) : IsGaussianZeroShellLaw d a psi (mu.map (ShellField.translate z)) := by
  have hz := ShellField.measurable_translate z
  have hgaussian := hmu.gaussian.comp_right
    (fun p : Vec d × Fin d × Fin d => (p.1 + z, p.2))
  constructor
  · constructor
    intro I
    have hI : Measurable (fun (j : ShellField d) (p : I) => j p.1.1 p.1.2.1 p.1.2.2) :=
      Measurable.of_eval fun p => ShellField.measurable_eval_entry p.1.1 p.1.2.1 p.1.2.2
    refine ⟨hI.aemeasurable, ?_⟩
    change IsGaussian ((mu.map (ShellField.translate z)).toMeasure.map
      (fun (j : ShellField d) (p : I) => j p.1.1 p.1.2.1 p.1.2.2))
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hI hz]
    simpa only [Function.comp_def, Finset.restrict_def, ShellField.translate_apply] using
      (hgaussian.hasGaussianLaw I).isGaussian_map
  · intro x i k
    rw [ProbabilityMeasure.toMeasure_map, integral_map hz.aemeasurable
      (ShellField.measurable_eval_entry x i k).aestronglyMeasurable]
    simpa only [ShellField.translate_apply] using hmu.mean_zero (x + z) i k
  · intro x y i k l m
    have hxy : Measurable (fun j : ShellField d => j x i k * j y l m) :=
      (ShellField.measurable_eval_entry x i k).mul
      (ShellField.measurable_eval_entry y l m)
    rw [ProbabilityMeasure.toMeasure_map, integral_map hz.aemeasurable hxy.aestronglyMeasurable]
    simpa only [ShellField.translate_apply, add_sub_add_right_eq_sub] using
      hmu.covariance (x + z) (y + z) i k l m

/-- Translation preserves the canonical Gaussian zero-shell law. -/
theorem map_translate_gaussianZeroShellLaw (hpsi : IsShellProfile d psi) (a : ℝ) (z : Vec d) :
    (gaussianZeroShellLaw d a psi).map (ShellField.translate z) = gaussianZeroShellLaw d a psi := by
  have hmu := gaussianZeroShellLaw_characterization hpsi a
  exact isGaussianZeroShellLaw_unique (isGaussianZeroShellLaw_map_translate hmu z) hmu

end SpontaneousStochasticity.Gaussian
