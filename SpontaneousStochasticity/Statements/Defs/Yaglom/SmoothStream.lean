module

public import Homogenization.Ambient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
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

/-- The smooth, compactly supported skew-symmetric matrix fields h on ℝᵈ. -/
abbrev SmoothStream (d : ℕ) := {h : Vec d → Mat d //
  ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ ∀ x, matTranspose (h x) = -h x}

end SpontaneousStochasticity.Yaglom
