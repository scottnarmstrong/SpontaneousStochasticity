module

public import MarkovProcess.Lifetime.ExitTime
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Algsuperdiff.Frozen.Assumptions.ShellField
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

/-- Discounted real occupation up to the first exit, with strict survival (a copy of
`Viscous.occupationIntegral`). -/
noncomputable def occupationIntegral {X : Type*} [TopologicalSpace X]
    (Q : Set X) (lam : ℝ) (F : X → ℝ) (w : ContinuousPath X) : ℝ :=
  ∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w},
    Real.exp (-lam * t) * F (w (Real.toNNReal t))

end SpontaneousStochasticity.Yaglom
