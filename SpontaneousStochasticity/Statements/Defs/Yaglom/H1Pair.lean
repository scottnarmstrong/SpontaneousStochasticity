module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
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

/-- An L² scalar and an L² vector field, used to record the scalar and its weak gradient. -/
noncomputable abbrev H1Pair (d : ℕ) := WholeL2 d × Lp (EVec d) 2 (volume : Measure (Vec d))

end SpontaneousStochasticity.Yaglom
