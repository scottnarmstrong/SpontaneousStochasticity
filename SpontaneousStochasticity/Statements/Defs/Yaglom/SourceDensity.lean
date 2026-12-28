module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
public import SpontaneousStochasticity.Statements.Defs.Yaglom.Increment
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

/-- The source pairing ⟨δᵧθ, δᵧ(f − λθ)⟩ at separation y. -/
noncomputable def sourceDensity {d : ℕ} (w f : WholeL2 d) (lam : PosReal) (y : EVec d) : ℝ :=
  scalarProduct (increment (⇑w) y) (increment (⇑(f - lam.1 • w)) y)

end SpontaneousStochasticity.Yaglom
