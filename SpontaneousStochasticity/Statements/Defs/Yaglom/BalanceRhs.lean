module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.SphereMean
public import SpontaneousStochasticity.Statements.Defs.Yaglom.BallMean
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SourceDensity
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RadialDensity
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

/-- The diffusion, dissipation and source terms in the two-point formula for Y^ν(r)/r. -/
noncomputable def balanceRhs {d : ℕ} (nu lam : PosReal) (f : WholeL2 d) (w : H1Pair d) (r : PosReal) : ℝ :=
  (2 * nu.1 / r.1) * sphereMean (radialDensity w r) -
    (4 / (d : ℝ)) * (nu.1 * ‖w.2‖^2) + (2 / (d : ℝ)) * ballMean r (sourceDensity w.1 f lam)

end SpontaneousStochasticity.Yaglom
