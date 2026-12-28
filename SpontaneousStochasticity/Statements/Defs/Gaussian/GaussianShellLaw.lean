module

public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.ShellSequenceLawOf
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The law of the Gaussian shells `j_n(x) = a 3^{γn} (psi * W_n)(3^{-n} x)`. -/
@[expose] noncomputable def gaussianShellLaw (d : ℕ) (gamma a : ℝ) (psi : Vec d → ℝ) :
    ProbabilityMeasure (ShellSequence d) :=
  shellSequenceLawOf gamma (gaussianZeroShellLaw d a psi)

end SpontaneousStochasticity.Gaussian
