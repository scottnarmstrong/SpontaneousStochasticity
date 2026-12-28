module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SphereMean
public import SpontaneousStochasticity.Statements.Defs.Yaglom.Increment
import Algsuperdiff.Frozen.Assumptions.ShellField
import MarkovProcess.Path.Basic
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Distribution.TestFunction

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The direction average of the squared L² increment ‖δᵣₑθ‖₂². -/
noncomputable def structureFunction {d : ℕ} (w : WholeL2 d) (r : ℝ) : ℝ :=
  sphereMean (fun e => ∫ x, (increment (⇑w) (r • e.1) x)^2)

end SpontaneousStochasticity.Yaglom
