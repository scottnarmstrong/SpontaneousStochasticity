module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
public import SpontaneousStochasticity.Statements.Defs.Yaglom.ScalarProduct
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

/-- The whole-space dissipation 𝒟(θ) = −⟨θ,Lθ⟩. -/
noncomputable def totalDissipation {d : ℕ} (u v : WholeL2 d) : ℝ := -scalarProduct (⇑u) (⇑v)

end SpontaneousStochasticity.Yaglom
