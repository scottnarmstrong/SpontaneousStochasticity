module

public import SpontaneousStochasticity.Deductions.Results.Domain
public import SpontaneousStochasticity.Deductions.Dictionary.Main
public import SpontaneousStochasticity.Deductions.Balance.Main
public import SpontaneousStochasticity.Deductions.Angular.Main
public import SpontaneousStochasticity.Deductions.Mass.Main
public import SpontaneousStochasticity.Yaglom.Current.Pairing
public import SpontaneousStochasticity.Deductions.Results.Variance
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily

/-! # Yaglom identities -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open CurrentResults

/-- Lemma 12.6: the angular pairing identity. -/
theorem angularFlux : angularFluxStmt := CurrentResults.angular

/-- Lemma 12.1: the smooth balance identity. -/
theorem smoothBalance : smoothBalanceStmt := Dictionary.smoothBalance angularFlux

/-- Lemma 12.1: translated balance and convergence. -/
theorem twoPointBalanceTranslated : twoPointBalanceStmt :=
  Balance.twoPointBalanceTranslated smoothBalance dissResolvent

end SpontaneousStochasticity.Deductions.Results
