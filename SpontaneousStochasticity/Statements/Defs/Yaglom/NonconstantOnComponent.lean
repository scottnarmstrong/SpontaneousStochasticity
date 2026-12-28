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

/-- The condition that θ is not almost everywhere constant on some connected component of {χ > 0}. -/
noncomputable def NonconstantOnComponent {d : ℕ} {G : Opens (Vec d)}
    (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) (chi : 𝓓(G, ℝ)) : Prop :=
  ∃ x ∈ {y | 0 < chi y}, ¬ ∃ a : ℝ, ∀ᵐ y ∂volume.restrict (connectedComponentIn {z | 0 < chi z} x), u y = a

end SpontaneousStochasticity.Yaglom
