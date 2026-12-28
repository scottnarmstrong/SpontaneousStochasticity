module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.SmoothStream
public import Homogenization.Sobolev.WeakDerivatives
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

/-- The velocity ∇·h of a smooth stream h, with the matrix divergence taken by columns. -/
noncomputable def streamVelocity {d : ℕ} (h : SmoothStream d) (x : Vec d) : Vec d :=
  fun j => ∑ i, fderiv ℝ (fun z => h.1 z i j) x (basisVec i)

end SpontaneousStochasticity.Yaglom
