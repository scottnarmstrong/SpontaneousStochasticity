module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.SepBall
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

/-- The separation ball Bᵣ₀ as the open domain for compactly supported smooth tests. -/
noncomputable def separationOpen (d : ℕ) (r0 : PosReal) : Opens (EVec d) :=
  ⟨SepBall d r0, Metric.isOpen_ball⟩

end SpontaneousStochasticity.Yaglom
