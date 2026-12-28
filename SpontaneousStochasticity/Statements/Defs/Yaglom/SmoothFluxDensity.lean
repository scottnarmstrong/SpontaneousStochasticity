module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
public import SpontaneousStochasticity.Statements.Defs.Yaglom.UnitSphere
public import SpontaneousStochasticity.Statements.Defs.Yaglom.StreamVelocity
public import SpontaneousStochasticity.Statements.Defs.Yaglom.Increment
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

/-- The longitudinal velocity increment at separation re times the squared scalar increment |δᵣₑθ|². -/
noncomputable def smoothFluxDensity {d : ℕ} (h : SmoothStream d) (w : WholeL2 d)
    (r : PosReal) (e : UnitSphere d) (x : Vec d) : ℝ :=
  vecDot (increment (streamVelocity h) (r.1 • e.1) x) (WithLp.ofLp e.1) * (increment (⇑w) (r.1 • e.1) x)^2

end SpontaneousStochasticity.Yaglom
