module

public import Homogenization.Ambient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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

/-- The real L² pairing ⟨f,w⟩ given by the spatial integral of the product. -/
noncomputable def scalarProduct {d : ℕ} (f w : Vec d → ℝ) : ℝ := ∫ x, f x * w x

end SpontaneousStochasticity.Yaglom
