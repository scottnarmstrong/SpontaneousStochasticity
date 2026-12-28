module

public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.Analysis.Distribution.TestFunction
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

/-- The vector test w∇χ obtained by multiplying the window gradient by the scalar w. -/
noncomputable def windowGrad {d : ℕ} {G : Opens (Vec d)} (chi : 𝓓(G, ℝ))
    (w : Vec d → ℝ) (x : Vec d) : Vec d := fun i => w x * fderiv ℝ (⇑chi) x (basisVec i)

end SpontaneousStochasticity.Yaglom
