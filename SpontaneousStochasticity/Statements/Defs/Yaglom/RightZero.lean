module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import Mathlib.Topology.MetricSpace.Basic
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

/-- The filter for limits through positive real numbers tending to zero. -/
noncomputable def rightZero : Filter PosReal :=
  Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))

end SpontaneousStochasticity.Yaglom
