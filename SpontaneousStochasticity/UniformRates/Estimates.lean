module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
public import SpontaneousStochasticity.UniformRates.Interfaces.Closed
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
public import SpontaneousStochasticity.UniformRates.Interfaces.Rates
import SpontaneousStochasticity.UniformRates.Assembly
import SpontaneousStochasticity.UniformRates.Interfaces.Rates
import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.UniformRates.Cell.Center
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Diffres.Viscosity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import SpontaneousStochasticity.Newton.NewtonianField
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Bilinear.LocalEnergy
import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Bilinear.LoadContinuity
import SpontaneousStochasticity.ABKHomogenization.Homogenization
import SpontaneousStochasticity.Bilinear.CutoffDatum
import SpontaneousStochasticity.Bilinear.InteriorScales
import SpontaneousStochasticity.Perturb.SmoothLoad
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PenalizedBoundaryComparison
import SpontaneousStochasticity.Bilinear.UpperShellMoment
import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Bilinear.DepthFactors
import SpontaneousStochasticity.Bilinear.PairFactorMoments
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.UniformRates.Completion.Main
import SpontaneousStochasticity.UniformRates.Continuity.Main
import SpontaneousStochasticity.UniformRates.Dyadic.Main
import SpontaneousStochasticity.UniformRates.Interpolation.Main
import SpontaneousStochasticity.UniformRates.LevelEnergy.Main
import SpontaneousStochasticity.UniformRates.LogMeans.Main
import SpontaneousStochasticity.UniformRates.Oscillation.Main
import SpontaneousStochasticity.UniformRates.Interfaces.Whitney
import SpontaneousStochasticity.UniformRates.Summation.Layers
import SpontaneousStochasticity.UniformRates.Summation.Majorant
import SpontaneousStochasticity.UniformRates.Summation.Moment
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.UniformRates.Suprema.Main
import SpontaneousStochasticity.UniformRates.Transport.Main
import SpontaneousStochasticity.UniformRates.UnitCauchy.Main
import SpontaneousStochasticity.UniformRates.Whitney.Main

/-! # The uniform rates of Propositions 2.5 and 7.3 -/

public section

namespace SpontaneousStochasticity.UniformRates

/-- Lemma 3.6. Boundary Hölder regularity on cubes, and joint continuity in
viscosity and position. -/
theorem cubeRegularity : cubeHolderStmt := cubeHolder (oscillation levelEnergy)

/-- The suprema over loads, test functions and points which occur in
Propositions 2.5 and 7.3 are random variables, so that the integrals in
these propositions are expectations. -/
theorem suprema : supremaMeasurableStmt := supremaMeasurable cubeRegularity

/-- Proposition 7.3. The killed resolvents on all lattice cubes converge in
the norms of operators on bounded and on square integrable functions, with a rate. -/
theorem closedCubeRate : closedCubeStmt :=
  closedCube (unitCauchy suprema (dyadicRate suprema (logMeans suprema)) interpolation)
    transport completion

end SpontaneousStochasticity.UniformRates
