module

public import SpontaneousStochasticity.Statements.Defs.Gaussian.ProfileAutocorr
public import Algsuperdiff.Assumptions.ShellField.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Characterization of the law of the zero shell `a (psi * W)` of the Gaussian example:
centred, jointly Gaussian point values, with covariance
`a² (psi ⋆ psi)(y - x) (δ_il δ_km - δ_im δ_kl)` (antisymmetric white noise with independent
standard entries above the diagonal). -/
structure IsGaussianZeroShellLaw (d : ℕ) (a : ℝ) (psi : Vec d → ℝ)
    (mu : ProbabilityMeasure (ShellField d)) : Prop where
  gaussian : IsGaussianProcess
    (fun (p : Vec d × Fin d × Fin d) (j : ShellField d) => j p.1 p.2.1 p.2.2) mu.toMeasure
  mean_zero : ∀ (x : Vec d) (i k : Fin d), ∫ j, j x i k ∂mu.toMeasure = 0
  covariance : ∀ (x y : Vec d) (i k l m : Fin d),
    ∫ j, j x i k * j y l m ∂mu.toMeasure =
      a ^ 2 * profileAutocorr psi (y - x) *
        ((if i = l ∧ k = m then 1 else 0) - (if i = m ∧ k = l then 1 else 0))

end SpontaneousStochasticity.Gaussian
