module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.SmoothStream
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

/-- Local uniform convergence of the smooth streams to the target stream k̃. -/
noncomputable def Approximates {d : ℕ} (h : ℕ → SmoothStream d) (k : Vec d → Mat d) : Prop :=
  TendstoLocallyUniformly (fun n => (h n).1) k atTop

end SpontaneousStochasticity.Yaglom
