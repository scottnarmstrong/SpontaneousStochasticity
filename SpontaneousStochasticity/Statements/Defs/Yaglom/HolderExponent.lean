module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.SepBall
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

/-- The Hölder estimate on Bᵣ₀ with exponent β and one constant for all pairs of separations. -/
def HolderExponent {d : ℕ} {r0 : PosReal} {T : Type*} [PseudoMetricSpace T]
    (F : SepBall d r0 → T) (beta : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, dist (F x) (F y) ≤ C * Real.rpow (dist x y) beta

end SpontaneousStochasticity.Yaglom
