module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import MarkovProcess.Lifetime.ExitTime
public import Mathlib.Topology.Sets.Opens

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

/-- Expected value at time `t`, killed on exiting `G`. Taking `G = univ`
gives the whole-space transition. For unbounded data the (L^2) action
uses the integrable expectation at almost every starting point. -/
@[expose] noncomputable def pathTransition {d : ℕ} (L : Vec d → PathLaw d)
    (G : TopologicalSpace.Opens (Vec d)) (t : ℝ≥0) (f : Vec d → ℝ) (x : Vec d)
    (_hf : Integrable (fun w : ContinuousPath (Vec d) => f (w t))
      ((L x).toMeasure.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime G w})) : ℝ :=
  ∫ w in {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime G w},
    f (w t) ∂(L x).toMeasure

end SpontaneousStochasticity
