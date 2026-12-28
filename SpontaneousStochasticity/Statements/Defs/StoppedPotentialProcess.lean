module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import MarkovProcess.Path.ExitTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Sets.Opens

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- The discounted potential evaluated at the stopped path, plus the
discounted source occupation up to the same stopping time. -/
@[expose] noncomputable def stoppedPotentialProcess {d : ℕ}
    (Q : TopologicalSpace.Opens (Vec d)) (lam : ℝ) (u f : C(Vec d, ℝ))
    (t : ℝ≥0) (p : ContinuousPath (Vec d)) : ℝ :=
  let stopped := ContinuousPath.exitTimeTrunc Q t p
  Real.exp (-lam * (stopped : ℝ)) * u (p stopped) +
    ∫ s in (0 : ℝ)..(stopped : ℝ), Real.exp (-lam * s) * f (p s.toNNReal)

end SpontaneousStochasticity
