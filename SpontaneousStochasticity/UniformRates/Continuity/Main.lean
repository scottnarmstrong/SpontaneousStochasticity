module

public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.Continuity.Estimate
import SpontaneousStochasticity.UniformRates.Continuity.Viscosity

/-! # Boundary regularity and continuity at positive viscosity -/

public section

namespace SpontaneousStochasticity.UniformRates

/-- Lemma 3.6. A decrease of the oscillation gives a uniform boundary
Hölder estimate modulo constant skew matrices and joint continuity in
positive viscosity and position for each nonnegative discount. -/
theorem cubeHolder (osc : oscillationStmt) : cubeHolderStmt := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  exact ⟨Continuity.holderEstimate osc hd, Continuity.jointContinuity osc hd⟩

end SpontaneousStochasticity.UniformRates
