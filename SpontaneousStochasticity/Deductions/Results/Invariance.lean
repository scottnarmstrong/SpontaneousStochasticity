module

public import SpontaneousStochasticity.Interfaces.Markov
public import SpontaneousStochasticity.Deductions.Results.Exits
public import SpontaneousStochasticity.Deductions.Invariance.Main
public import SpontaneousStochasticity.Deductions.Invariance.Restart
public import SpontaneousStochasticity.Deductions.Compact.Main
public import SpontaneousStochasticity.Deductions.Weighted.Main
public import SpontaneousStochasticity.Deductions.Particles.Main
public import SpontaneousStochasticity.Shell.Law
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Markov.PathRestart
public import MarkovProcess.Path.Stopping
public import SpontaneousStochasticity.Energyform.Resolvent
public import SpontaneousStochasticity.Energyform.Cutoff
public import SpontaneousStochasticity.Energyform.TestExtension
public import SpontaneousStochasticity.Scalar.Scalar

/-! # Invariance, semigroups, and energy -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Interfaces.Invariance Interfaces.Energyform Interfaces.Scalar

/-- Lemma 8.4(i): invariance and duality for both signs. -/
theorem dissInvariance : dissInvarianceStmt :=
  Invariance.dissInvariance viscousLaws duality selectionProp

/-- Lemma 8.4(ii): contraction semigroups. -/
theorem dissInvarianceIi : dissInvarianceIiStmt :=
  Invariance.dissInvarianceIi viscousLaws duality selectionProp

/-- Lemma 8.5: whole-space resolvent. -/
theorem dissResolvent : dissResolventStmt :=
  Energyform.dissResolventStmt_cond dissInvarianceIi

/-- Proposition 2.17(i): viscous energy identities. -/
theorem dissipationI : dissipationIStmt :=
  Scalar.dissipationIStmt_cond dissInvarianceIi dissResolvent
    Energyform.dissCutoffStmt_cond Energyform.dissTestExtensionStmt_cond

/-- Proposition 2.17(ii): strong convergence and limiting energy loss. -/
theorem dissipationIi : dissipationIiStmt := Compact.dissipationIi dissInvarianceIi

/-- Proposition 2.17: both energy identities. -/
theorem dissipation : dissipationStmt := ⟨dissipationI, dissipationIi⟩

/-- Lemma 8.6: weighted energy. -/
theorem weightedEnergy : PathResults.weightedEnergyStmt :=
  Weighted.weightedEnergy viscousLaws dissInvarianceIi dissResolvent

/-- Corollary 8.3: independent particles on the common event. -/
theorem severalParticles : PathResults.independentParticlesStmt :=
  Particles.independentParticles commonEvent

/-- Corollary 8.3: product laws at a fixed selected sample. -/
theorem particles_of_selected : type_of% (@Particles.particles_of_selected) :=
  @Particles.particles_of_selected

/-- The selected law has the deterministic integral restart identity. -/
theorem deterministicRestart :
    Interfaces.Markov.deterministicRestartStmt := by
  intro d hd γ hg P A hreg L hL j
  refine ⟨Invariance.limit_continuous viscousLaws hd hg hL j, ?_⟩
  obtain ⟨K, hM⟩ := Invariance.limit_strongMarkov viscousLaws hd hg hL j
  intro t x Xi F hXi
  exact Markov.integral_mul_of_deterministic_restart (Markov.selectedPathKernel (L j) hM.1) x t
    (Markov.deterministic_restart_of_isStrongMarkovPathFamily hM x t)
    Xi F hXi Xi.isBounded_range F.continuous.measurable F.isBounded_range

end SpontaneousStochasticity.Deductions.Results
