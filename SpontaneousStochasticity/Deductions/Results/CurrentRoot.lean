module

public import SpontaneousStochasticity.Deductions.Results.Current
public import SpontaneousStochasticity.Deductions.Current.Main

/-! # The common event for current limits, equality and stopped tests -/

public section

namespace SpontaneousStochasticity.Deductions.Results

/-- Theorem 1.7: current convergence, equality cases, and path-law uniqueness. -/
theorem currentPathLaw : type_of% (Deductions.Current.potentialCurrentPathLaw relaxedEnergy uniformSobolev graphOnPaths stoppedTests
    killedSemigroup closedEvent) :=
  Deductions.Current.potentialCurrentPathLaw relaxedEnergy uniformSobolev graphOnPaths stoppedTests
    killedSemigroup closedEvent

end SpontaneousStochasticity.Deductions.Results
