module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OccupationIntegral
public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import Mathlib.Probability.Moments.Variance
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

/-- The variance of the discounted whole-space occupation integral O_λ f under the path law started at x. -/
noncomputable def occupationVariance {d : ℕ} (L : Vec d → PathLaw d) (lam : PosReal)
    (f : WholeL2 d) (x : Vec d) : ℝ :=
  ProbabilityTheory.variance (occupationIntegral Set.univ lam.1 (⇑f)) (L x).toMeasure

end SpontaneousStochasticity.Yaglom
