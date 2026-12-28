module

public import SpontaneousStochasticity.Deductions.Results.Current
public import SpontaneousStochasticity.Deductions.Results.Commutator
public import SpontaneousStochasticity.Deductions.Graph.Main
public import SpontaneousStochasticity.Deductions.Pairing.Main
public import SpontaneousStochasticity.Deductions.Defects.Main
public import SpontaneousStochasticity.Deductions.Domain.Main
public import SpontaneousStochasticity.Deductions.Results.Stationary
public import SpontaneousStochasticity.CutoffRegularity.Regularity

/-! # Local dissipation and generator domain -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open CurrentResults Interfaces.Domain

/-- Lemma 10.9: approximation of the generator graph. -/
theorem graphBounds : graphBoundsStmt :=
  Graph.graphBounds killedSemigroup dissInvarianceIi dissResolvent dissipation gradientEstimate uniformSobolev

/-- Lemma 10.9: intrinsic localized current pairing. -/
theorem graphPairing : graphPairingStmt := Pairing.graphPairing graphBounds gradientEstimate streamBounds.2 streamBounds.1

/-- Lemma 10.9: local dissipation. -/
theorem localDissipation : localDissipationStmt :=
  Defects.localDissipation graphPairing gradientEstimate uniformSobolev cellTests

/-- Lemma 10.9: graph facts and vanishing criterion. -/
theorem graphFacts : graphFactsStmt :=
  Defects.graphFacts graphPairing gradientEstimate uniformSobolev cellTests

/-- Lemma 10.9: cutoff bounds. -/
theorem cutoffBounds : cutoffBoundsStmt :=
  Defects.cutoffBounds graphPairing gradientEstimate uniformSobolev cellTests

/-- Proposition 2.16: locality of the flux. -/
theorem domainFluxLocality : domainFluxLocalityStmt := Domain.domainFluxLocality localDissipation

/-- Proposition 2.16: subcritical generator domain estimates. -/
theorem domainI : domainIStmt := Domain.domainI localDissipation

/-- Proposition 2.16: critical domain estimates. -/
theorem domainIi : domainIiStmt :=
  Domain.domainIi localDissipation endpointCommutator

/-- Proposition 2.16: both domain clauses. -/
theorem domainProposition : domainIStmt ∧ domainIiStmt :=
  ⟨domainI, domainIi⟩

/-- Proposition 2.2 at a fixed disorder constant. -/
theorem cutoffRegularityAt : type_of% (@CutoffRegularity.cutoff_regularity) := by
  intro d inst c hc
  obtain ⟨k, hk, h⟩ := cutoffRegularity d
  obtain ⟨C1, Creg, g, hg⟩ := h c hc
  exact ⟨k, C1, Creg, g, hk, hg⟩

end SpontaneousStochasticity.Deductions.Results
