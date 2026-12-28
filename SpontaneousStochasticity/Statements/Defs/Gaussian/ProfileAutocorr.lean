module

public import Homogenization.Ambient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Algsuperdiff.Frozen.Assumptions.ShellField
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Probability.Notation

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The autocorrelation `∫ psi(u) psi(u + z) du` of a profile. -/
@[expose] noncomputable def profileAutocorr {d : ℕ} (psi : Vec d → ℝ) (z : Vec d) : ℝ :=
  ∫ u, psi u * psi (u + z)

end SpontaneousStochasticity.Gaussian
