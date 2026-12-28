module

public import SpontaneousStochasticity.Statements.Defs.BoundedLipschitzDist
public import SpontaneousStochasticity.Statements.Defs.GaussianLaw

/-! # Distance to a best Gaussian fit -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory

/-- The infimum of the bounded-Lipschitz distance over Gaussian means and all
positive semidefinite covariances. -/
@[expose] noncomputable def gaussianFitDistance {d : ℕ}
    (mu : ProbabilityMeasure (Vec d)) : ℝ :=
  sInf {v : ℝ | ∃ (a : Vec d) (S : Mat d) (hS : S.PosSemidef),
    v = boundedLipschitzDist mu (gaussianLaw a S hS)}

end SpontaneousStochasticity
