module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.DirectionMeasure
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

/-- The normalized surface integral ⨍ over the unit sphere ∂B₁. -/
noncomputable def sphereMean {d : ℕ} (a : UnitSphere d → ℝ) : ℝ :=
  ∫ e, a e ∂directionMeasure d

end SpontaneousStochasticity.Yaglom
