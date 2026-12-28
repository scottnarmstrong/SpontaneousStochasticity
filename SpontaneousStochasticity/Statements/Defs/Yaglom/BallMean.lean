module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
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

/-- The normalized Lebesgue integral ⨍ over the ball Bᵣ centered at zero. -/
noncomputable def ballMean {d : ℕ} (r : PosReal) (a : EVec d → ℝ) : ℝ :=
  ((volume : Measure (EVec d)).real (Metric.ball 0 r.1))⁻¹ * ∫ y in Metric.ball 0 r.1, a y

end SpontaneousStochasticity.Yaglom
