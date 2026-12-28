module

public import Homogenization.Ambient.Euclidean
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Bounded-Lipschitz distance with the sum norm -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory
open scoped BoundedContinuousFunction

/-- The supremum over tests with sup norm plus Euclidean Lipschitz seminorm at most one. -/
@[expose] noncomputable def boundedLipschitzDist {d : ℕ}
    (mu eta : ProbabilityMeasure (Vec d)) : ℝ :=
  sSup {v : ℝ | ∃ (g : Vec d →ᵇ ℝ) (K : ℝ), 0 ≤ K ∧ ‖g‖ + K ≤ 1 ∧
    (∀ x y, |g x - g y| ≤ K * euclideanDist x y) ∧
    v = |(∫ x, g x ∂mu.toMeasure) - (∫ x, g x ∂eta.toMeasure)|}

end SpontaneousStochasticity
