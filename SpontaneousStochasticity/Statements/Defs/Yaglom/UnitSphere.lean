module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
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

/-- The unit sphere ∂B₁ of ℝᵈ. -/
abbrev UnitSphere (d : ℕ) := Metric.sphere (0 : EVec d) 1

end SpontaneousStochasticity.Yaglom
