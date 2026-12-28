module

import SpontaneousStochasticity.Deductions.Results.Viscous
import SpontaneousStochasticity.Deductions.Results.Exits
import SpontaneousStochasticity.Deductions.Results.Invariance
import SpontaneousStochasticity.Deductions.Results.FixedTime
public import SpontaneousStochasticity.PathResults.Interfaces.Cubes
public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
public import SpontaneousStochasticity.PathResults.Interfaces.Events
public import SpontaneousStochasticity.PathResults.Interfaces.FixedTime
public import SpontaneousStochasticity.PathResults.Interfaces.Heat
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.PathResults.Assembly.Comparison
import SpontaneousStochasticity.PathResults.Interfaces.Events
import SpontaneousStochasticity.PathResults.Assembly.Exits
import SpontaneousStochasticity.Statements.QuenchedPathSelection
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.Threshold.Smallness
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.PathResults.Assembly.FixedTime
import SpontaneousStochasticity.Coverage.Particles.DeterministicRestart
import SpontaneousStochasticity.Coverage.Particles.Transition
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order.Compact
import SpontaneousStochasticity.Coverage.Particles.ProductMeasure
import MarkovProcess.Trajectory.StoppingLtTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import MarkovProcess.Restart.CountableStoppingRestartMeasure
import MarkovProcess.Path.StoppingTimeDyadicCeiling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.LeftRightNhds
import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.PathResults.Containment.Main
import SpontaneousStochasticity.PathResults.Interfaces.Cubes
import SpontaneousStochasticity.PathResults.Diffusive.Comparison
import SpontaneousStochasticity.PathResults.Diffusive.Geometry
import SpontaneousStochasticity.PathResults.Diffusive.Tails
import SpontaneousStochasticity.Sharp.Dyadic.Profile
import SpontaneousStochasticity.Sharp.Dyadic.Rates
import SpontaneousStochasticity.PathResults.Duality.Main
import SpontaneousStochasticity.PathResults.ExitGrid.Main
import SpontaneousStochasticity.PathResults.FreeResponse.Average
import SpontaneousStochasticity.PathResults.FreeResponse.Data
import SpontaneousStochasticity.PathResults.GreenCube.Main
import SpontaneousStochasticity.PathResults.GreenOperator.Main
import SpontaneousStochasticity.PathResults.GreenVariation.Main
import SpontaneousStochasticity.PathResults.HeatImages.Main
import SpontaneousStochasticity.PathResults.LocalizedResponse.Main
import SpontaneousStochasticity.PathResults.Occupation.Main
import SpontaneousStochasticity.PathResults.Pairing.Main
import SpontaneousStochasticity.PathResults.Pointwise.Main
import SpontaneousStochasticity.PathResults.Prescribed.Main
import SpontaneousStochasticity.PathResults.Selection.Main
import SpontaneousStochasticity.PathResults.StoppedLimit.Main
import SpontaneousStochasticity.PathResults.StoppedUniqueness.Main
import SpontaneousStochasticity.PathResults.UnitSource.Main
import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Viscous.Tests.Cube
import SpontaneousStochasticity.LimitSelection.CubeData
import SpontaneousStochasticity.LimitSelection.ViscousIterate
import SpontaneousStochasticity.Resolvent.Killed.Representative
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionGeometry
import Homogenization.Sobolev.H1.Definitions
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddPackagingCore
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepCornerTransportNorms
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryReflectionChain
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Homogenization.Sobolev.PotentialSolenoidalL2
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionBox
import Homogenization.Sobolev.Foundations.AxisCube
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryLocalRepresentative
import SpontaneousStochasticity.Resolvent.Killed.LocalUniformLimit
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm
import SpontaneousStochasticity.Classical.Tightness
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Modulus.StreamBounds
import SpontaneousStochasticity.Interfaces.Tight
import MarkovProcess.Path.Exhaustion
import SpontaneousStochasticity.Contain.Oscillation
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.CoarseGraining.ThetaEllipticity
import SpontaneousStochasticity.Contain.HalfCube
import SpontaneousStochasticity.Contain.DecayArithmetic
import SpontaneousStochasticity.Contain.MoserLocal
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import SpontaneousStochasticity.Gauge.Covariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MarkovProcess.Path.ExitTimeShift
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import SpontaneousStochasticity.Tight.GridSelection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.TimeGrid
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Sequences
import SpontaneousStochasticity.PathResults.Weighted.Main
import SpontaneousStochasticity.UniformRates.Main

/-! # The results on path laws, on solutions in cubes and at a fixed time -/

public section

namespace SpontaneousStochasticity.PathResults

/-- Lemma 7.5. Laws whose killed resolvents converge on cubes have a limit, which is
a Markov family and is determined by its killed resolvents. -/
theorem selectionOfLaws : selectionStmt :=
  Deductions.Results.selectionOfLaws

/-- Lemma 7.6. Duality of two Markov families and invariance of the Lebesgue measure. -/
theorem dualityOfLaws : dualityStmt :=
  Deductions.Results.duality

/-- Lemma 7.7. The discounted exit from a cube, for every bounded continuous
antisymmetric field. -/
theorem containmentInCubes : containmentStmt :=
  Deductions.Results.containment

/-- Proposition 7.8. The process at positive viscosity. -/
theorem viscousProcess : viscousLawsStmt :=
  Deductions.Results.viscousLaws

/-- Lemma 7.13. The modulus of continuity on a time grid and the far field. -/
theorem exitsOnGrid : exitGridStmt :=
  Deductions.Results.exitGrid

/-- Proposition 8.1. The common event. -/
theorem limitEvent : commonEventStmt :=
  Deductions.Results.commonEvent

/-- Corollary 8.3. Several independent particles. -/
theorem severalParticles : independentParticlesStmt :=
  Deductions.Results.severalParticles

/-- Lemma 8.6. The weighted energy of killed and whole-space solutions. -/
theorem weightedIdentity : weightedEnergyStmt :=
  Deductions.Results.weightedEnergy

/-- Lemma 9.1, comparison at a point. -/
theorem pointwiseHeat : pointwiseComparisonStmt :=
  Deductions.Results.pointwiseHeat

/-- Lemma 9.1. The killed semigroup and the heat semigroup in a cube. -/
theorem heatComparison : semigroupComparisonStmt :=
  Deductions.Results.heatComparison

/-- Lemma 9.2. The Green operator in a cube. -/
theorem greenInCubes : greenCubeStmt :=
  Deductions.Results.greenInCubes

/-- Lemma 9.3. The cubes in which the process is close to a Brownian motion. -/
theorem diffusiveScales : diffusiveCubesStmt :=
  Deductions.Results.diffusiveScales

/-- Lemma 9.5. One step between two balls at a prescribed time. -/
theorem prescribedCrossing : prescribedStepStmt :=
  Deductions.Results.prescribedCrossing

/-- The change of the Green operator when one shell is reversed (Step 2 of Lemma 9.8). -/
theorem greenChange : greenVariationStmt :=
  Deductions.Results.greenChange

/-- Lemma 9.8. The response of the law at a fixed time to the reversal of one shell. -/
theorem flipOfShell : flipResponseStmt :=
  Deductions.Results.flipResponse

end SpontaneousStochasticity.PathResults
