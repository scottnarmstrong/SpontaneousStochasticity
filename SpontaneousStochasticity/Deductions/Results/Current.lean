module

public import SpontaneousStochasticity.Deductions.Results.Invariance
public import SpontaneousStochasticity.CurrentResults.Estimates
public import SpontaneousStochasticity.Deductions.Relaxation.Main
public import SpontaneousStochasticity.Deductions.TrialBounds.Main
public import SpontaneousStochasticity.Deductions.Current.Results
public import SpontaneousStochasticity.Deductions.Graph.Main
public import SpontaneousStochasticity.Deductions.Rigidity.Main
public import SpontaneousStochasticity.Deductions.Trials.Main
public import SpontaneousStochasticity.Deductions.StrongTrials.Main
public import SpontaneousStochasticity.Deductions.Spreading.Positive
public import SpontaneousStochasticity.Modulus.StreamBounds
public import SpontaneousStochasticity.Deductions.Results.Stream
public import SpontaneousStochasticity.Deductions.Pairing.Multiplier
public import SpontaneousStochasticity.Killedgraph.Selected
public import SpontaneousStochasticity.PathModulus.FutureLaw
import all SpontaneousStochasticity.Deductions.Graph.Killed
import all SpontaneousStochasticity.Deductions.Current.Statements

/-! # Trial energy, relaxation and current limits -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open CurrentResults Interfaces.Current Interfaces.Killedgraph Interfaces.Oplimit
open Homogenization MeasureTheory MarkovProcess Set
open Algsuperdiff.Frozen.Assumptions

/-- Lemma 10.1: the cell estimate. -/
theorem cells : cellEstimateStmt := CurrentResults.cells

/-- Proposition 2.13: local gradient estimate. -/
theorem gradientEstimate : localGradientStmt := CurrentResults.gradientEstimate

/-- Corollary 2.14: rigidity. -/
theorem rigidity : Spreading.rigidityInput := Rigidity.rigidity gradientEstimate

/-- The local cell estimate on test functions. -/
theorem cellTests : cellTestsStmt := Rigidity.cellTests

/-- The selected Markov families on a full event. -/
theorem selectionMarkovOnEvent : Graph.selectionMarkovOnEventStmt := by
  intro d hd c hc
  obtain ⟨g, h⟩ := selectedFamily d hd c hc
  refine ⟨g, ?_⟩
  intro γ hγ P hP
  obtain ⟨V, hV, A, hA, L, hL, _, hM⟩ := h γ hγ P hP
  have he := canonicalFamily_eq hd ⟨hγ.1, hγ.2.trans g.2.2⟩ hV
  subst V
  exact ⟨A, hA, L, hL, fun j => ⟨_, ((hM j).2.2.1).choose_spec.1⟩⟩

/-- Lemma 10.3: killed semigroups from occupations. -/
theorem killedSemigroup : killedSemigroupStmt :=
  Graph.killedSemigroup dissInvarianceIi occupationModulusI lattice iterates selectionMarkovOnEvent

/-- Lemma 10.4: loads and residuals. -/
theorem loadsResiduals : loadsResidualsStmt := CurrentResults.loads

/-- Proposition 10.5, Steps 1 and 2: limits of trial residuals. -/
theorem residualLimits : residualLimitsStmt := Relaxation.residualLimits loadsResiduals lattice

/-- Propositions 2.15 and 10.5: relaxation of the energy, with a quantitative gap. -/
theorem relaxedEnergy : relaxedEnergyStmt := Relaxation.relaxedEnergy loadsResiduals killedSemigroup lattice

/-- Lemma 10.6: graph on the common signed event. -/
theorem graphOnPaths : Current.graphOnPathsStmt :=
  Relaxation.killedGraph relaxedEnergy killedSemigroup

/-- Proposition 2.15(iii): equality case. -/
theorem equalityOnPaths : Current.equalityOnPathsStmt :=
  Relaxation.currentsIii graphOnPaths killedSemigroup

/-- Lemma 10.3: killed semigroups at every sample of a prescribed event. -/
theorem killedL2SemigroupExistsUnique : killedL2SemigroupExistsUniqueStmt :=
  Invariant.killedL2SemigroupExistsUniqueStmt_cond dissInvariance PathModulus.limitMarkovFutureLawStmt_cond

/-- Lemma 10.7: dual bounds on the trial support function. -/
theorem trialDuality : trialDualityStmt := TrialBounds.trialDuality gradientEstimate loadsResiduals lattice

/-- Lemma 10.7: subcritical Sobolev bounds. -/
theorem uniformSobolev : uniformSobolevStmt := TrialBounds.uniformSobolev gradientEstimate loadsResiduals lattice

/-- Proposition 2.15(i): potential and current limits. -/
theorem currentsI : Deductions.Current.currentsOnPathsStmt :=
  Deductions.Current.currentsI relaxedEnergy uniformSobolev

/-- Proposition 2.15: convergence of the distributional current. -/
theorem currentOnPaths : Deductions.Current.currentOnPathsStmt :=
  Deductions.Current.convergence uniformSobolev

/-- Proposition 2.15: uniqueness of an intrinsic limiting current. -/
theorem limitCurrentExistsUnique : type_of% (@Deductions.Current.limitCurrentExistsUnique) :=
  @Deductions.Current.limitCurrentExistsUnique

/-- The intrinsic current has the prescribed distributional divergence. -/
theorem currentsLimitDivergence : type_of% (@Deductions.Current.currentsLimitDivergence) :=
  @Deductions.Current.currentsLimitDivergence

/-- The infimum of the viscous energy in the viscosity variable. -/
theorem energyInfimum : energyInfimumStmt := Trials.energyInfimum

/-- Invariance under a constant skew addition. -/
theorem streamShift : streamShiftStmt := Trials.streamShift

/-- Proposition 3.2: simultaneous stream bounds. -/
theorem streamBounds : Pairing.StreamBounds :=
  ⟨@anchoredStream_tendstoLocallyUniformly, @Modulus.anchoredStream_quantitative_bounds⟩

/-- Strong Sobolev convergence of bounded-energy trials. -/
theorem strongTrials : strongTrialsStmt :=
  StrongTrials.strongTrials uniformSobolev streamBounds

end SpontaneousStochasticity.Deductions.Results
