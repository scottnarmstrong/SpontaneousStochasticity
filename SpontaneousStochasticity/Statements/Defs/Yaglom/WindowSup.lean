module

public import Homogenization.Ambient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Algsuperdiff.Frozen.Assumptions.ShellField
import MarkovProcess.Path.Basic
import Mathlib.Analysis.Distribution.TemperedDistribution

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The essential supremum norm ‖χ‖∞ of the window. -/
noncomputable def windowSup {d : ℕ} (chi : 𝓓((⊤ : Opens (Vec d)), ℝ)) : ℝ :=
  (eLpNorm (fun x : Vec d => chi x) ∞ (volume : Measure (Vec d))).toReal

end SpontaneousStochasticity.Yaglom
