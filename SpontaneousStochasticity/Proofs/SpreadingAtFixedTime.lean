module

public import SpontaneousStochasticity.Sharp.Statement
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
public import SpontaneousStochasticity.Statements.Defs.RescaledDifferenceLaw
public import SpontaneousStochasticity.Statements.Defs.GaussianFitDistance
import SpontaneousStochasticity.Deductions.Results.Main

/-! # The proof of the theorem on spreading at a fixed time -/

public section

namespace SpontaneousStochasticity.Proofs

/-- The sharp form of the theorem on spreading at a fixed time. -/
theorem spreadingAtFixedTime : Sharp.spreadingAtFixedTimeStmt :=
  @SpontaneousStochasticity.Deductions.Results.spreadingAtFixedTime

end SpontaneousStochasticity.Proofs
