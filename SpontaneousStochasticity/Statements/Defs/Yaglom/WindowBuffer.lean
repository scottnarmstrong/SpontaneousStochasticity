module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import Homogenization.Ambient.Basic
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

/-- The support condition supp χ + B̄ᵣ₀ ⊆ G for all translations up to radius r₀. -/
noncomputable def WindowBuffer {d : ℕ} {G : Opens (Vec d)} (chi : 𝓓(G, ℝ)) (r0 : PosReal) : Prop :=
  ∀ x ∈ tsupport (⇑chi), ∀ y ∈ Metric.closedBall (0 : EVec d) r0.1,
    x + WithLp.ofLp y ∈ (G : Set (Vec d))

end SpontaneousStochasticity.Yaglom
