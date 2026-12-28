module

public import SpontaneousStochasticity.Deductions.Results.Domain
public import SpontaneousStochasticity.Deductions.EndpointRemarks.Main
public import SpontaneousStochasticity.Deductions.BoundedResolvent.Main
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Main
public import SpontaneousStochasticity.SelectionGrid.CubeLimits
public import SpontaneousStochasticity.Occupation.Identification
public import SpontaneousStochasticity.Resolvent.MaxPrinciple

/-! # Generator domain remarks -/

public section

namespace SpontaneousStochasticity.Deductions.Results

/-- The logarithmic endpoint characterizes local constancy. -/
theorem endpoint : endpointStmt :=
  EndpointRemarks.endpoint localDissipation endpointCommutator

/-- The localized commutator rate. -/
theorem commutatorRate : commutatorRateStmt :=
  EndpointRemarks.commutatorRate localDissipation endpointCommutator
    @positiveBesselMultiplier @negativeBesselMultiplier @plancherel

/-- Resolvents with bounded source have locally Hölder representatives. -/
theorem boundedResolvent : boundedResolventStmt :=
  BoundedResolvent.boundedResolvent localDissipation killedSemigroup dissInvarianceIi
    dissResolvent @cutoffRegularityAt ABKHomogenization.effectiveDiffusivity_size

/-- Domain monotonicity for a nonnegative load. -/
theorem killedWeak_domain_mono : type_of% (@Resolvent.killedWeak_domain_mono) :=
  @Resolvent.killedWeak_domain_mono

/-- The closed-cube limit determines the zero extension. -/
theorem zeroKilledResolventExistsUnique : Interfaces.Gridselect.zeroKilledResolventExistsUniqueStmt :=
  SelectionGrid.zeroKilledResolventExistsUnique

/-- Identification for a single convergent killed load at a selected sample. -/
theorem killedIdentification : Interfaces.Occupation.killedIdentificationStmt :=
  SpontaneousStochasticity.Occupation.killedIdentificationStmt_cond

/-- The endpoint characterization for the Feller generator. -/
theorem fellerEndpoint : fellerEndpointStmt :=
  FellerEndpoint.fellerEndpoint localDissipation endpointCommutator
    @anchoredStream_tendstoLocallyUniformly @Modulus.anchoredStream_quantitative_bounds
    cellTests @killedWeak_domain_mono closedEvent zeroKilledResolventExistsUnique
    killedIdentification viscousLaws

end SpontaneousStochasticity.Deductions.Results
