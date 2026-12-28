module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.UnitSphere
public import SpontaneousStochasticity.Statements.Defs.Yaglom.Increment
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

/-- The radial derivative of the squared L² increment in direction e,
given by twice the pairing of δᵣₑθ with the translated directional gradient. -/
noncomputable def radialDensity {d : ℕ} (w : H1Pair d) (r : PosReal) (e : UnitSphere d) : ℝ :=
  2 * ∫ x, increment (⇑w.1) (r.1 • e.1) x *
    vecDot (WithLp.ofLp e.1) (WithLp.ofLp (w.2 (x + WithLp.ofLp (r.1 • e.1))))

end SpontaneousStochasticity.Yaglom
