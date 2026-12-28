module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
public import Homogenization.Ambient.Basic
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

/-- The increment δᵧw(x) = w(x + y) − w(x) at separation y. -/
def increment {d : ℕ} {T : Type*} [Sub T] (w : Vec d → T) (y : EVec d) (x : Vec d) : T :=
  w (x + WithLp.ofLp y) - w x

end SpontaneousStochasticity.Yaglom
