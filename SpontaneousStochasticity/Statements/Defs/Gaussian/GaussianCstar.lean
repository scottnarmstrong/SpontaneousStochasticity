module

public import Homogenization.Ambient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Algsuperdiff.Frozen.Assumptions.ShellField
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Probability.Notation

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The constant `(d - 1) a² ‖psi‖²_{L²} / (d log 3)`: the value of `c*` for the Gaussian example. -/
@[expose] noncomputable def gaussianCstar (d : ℕ) (a : ℝ) (psi : Vec d → ℝ) : ℝ :=
  ((d : ℝ) - 1) * a ^ 2 * (∫ x, psi x ^ 2) / ((d : ℝ) * Real.log 3)

end SpontaneousStochasticity.Gaussian
