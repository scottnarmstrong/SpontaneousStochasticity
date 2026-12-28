module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.SphereMean
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SmoothFluxDensity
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

/-- The flux Y_h^ν(r) for a smooth stream h, obtained by integrating the flux density in space
and averaging over unit directions. -/
noncomputable def smoothFlux {d : ℕ} (h : SmoothStream d) (w : WholeL2 d) (r : PosReal) : ℝ :=
  sphereMean (fun e => ∫ x, smoothFluxDensity h w r e x)

end SpontaneousStochasticity.Yaglom
