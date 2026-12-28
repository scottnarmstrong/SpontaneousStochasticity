module

import SpontaneousStochasticity.Deductions.Results.Block
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Rows
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
public import SpontaneousStochasticity.Interfaces.Contract
import SpontaneousStochasticity.BlockExpansion.Assembly
import SpontaneousStochasticity.BlockExpansion.AffineGroup.Main
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Main
import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Main
import SpontaneousStochasticity.BlockExpansion.Conditioning.Main
import SpontaneousStochasticity.BlockExpansion.CutoffFields.Main
import SpontaneousStochasticity.BlockExpansion.FirstMoment.Main
import SpontaneousStochasticity.BlockExpansion.FourthMoment.Main
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Caccioppoli
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Main
import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Main
import SpontaneousStochasticity.BlockExpansion.Localization.Main
import SpontaneousStochasticity.BlockExpansion.LocalPairing.Main
import SpontaneousStochasticity.BlockExpansion.LocalSums.Main
import SpontaneousStochasticity.BlockExpansion.Matrix.Main
import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Main
import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Viscosity
import SpontaneousStochasticity.BlockExpansion.ShellBounds.Main
import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.Smoothed.Inputs
import SpontaneousStochasticity.BlockExpansion.Smoothed.Projection
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top
import SpontaneousStochasticity.BlockExpansion.Smoothed.Moments
import SpontaneousStochasticity.BlockExpansion.Smoothed.Measurable
import SpontaneousStochasticity.BlockExpansion.Smoothed.Spatial
import SpontaneousStochasticity.BlockExpansion.Smoothed.Products
import SpontaneousStochasticity.BlockExpansion.Smoothed.Mollified
import SpontaneousStochasticity.Diffstat.FullGradient
import SpontaneousStochasticity.BlockExpansion.FluxTest.Main
import SpontaneousStochasticity.Deductions.Flux.Energy
import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.Grad.PotentialSpace
import SpontaneousStochasticity.Grad.SkewFieldFlux
import Homogenization.Sobolev.CubeEmbedding.LimitFiniteP
import Homogenization.Sobolev.W1p.FiniteMeasureDowngrade
import SpontaneousStochasticity.FractionalNecas.OpenCube
import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import SpontaneousStochasticity.Flux.WeakCompactness
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences
import SpontaneousStochasticity.Flux.Rescaling
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import SpontaneousStochasticity.Flux.LocalFields
import SpontaneousStochasticity.Ergodic.ShellStationarity
import SpontaneousStochasticity.Statements.Defs.OpenCube
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib
import Homogenization.Geometry.Translation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Int
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Ergodic.Triadic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Homogenization.Geometry.OriginCubeBoundaryPush
import Mathlib.Topology.UniformSpace.HeineCantor
import SpontaneousStochasticity.Flux.Pairing
import Mathlib.Analysis.Normed.Group.Bounded
import Homogenization.Sobolev.L2Ambient
import Homogenization.Sobolev.PotentialSolenoidalL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.Cellpair.CubePoincare
import SpontaneousStochasticity.Cellpair.Projection
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import SpontaneousStochasticity.Shell.SampleSpace
import SpontaneousStochasticity.Shell.WindowIndependence
import Mathlib.MeasureTheory.Measure.MeasuredSets
import SpontaneousStochasticity.Grad.GlobalPotential
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import SpontaneousStochasticity.BlockExpansion.Stationary.Flux
import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import SpontaneousStochasticity.Grad.FluxDuality
import SpontaneousStochasticity.LimitSelection.Compactness
import SpontaneousStochasticity.Grad.AnnealedAdjoint
import SpontaneousStochasticity.BlockExpansion.Stationary.Projection
import SpontaneousStochasticity.BlockExpansion.Variation.First
import SpontaneousStochasticity.BlockExpansion.Variation.Main

/-! # The contraction of Proposition 2.4 by adding a block of shells -/

public section

namespace SpontaneousStochasticity.BlockExpansion

/-- Lemma 4.13. Local Hölder and energy estimates for the cutoff fields. -/
theorem localRegularity : localEstimatesStmt :=
  Deductions.Results.localRegularity

/-- Lemma 4.14. The estimates below the cutoff scale and the pinned potentials. -/
theorem belowCutoffRegularity : belowCutoffStmt :=
  Deductions.Results.belowCutoffRegularity

/-- Lemma 4.15. The mollified stationary gradients. -/
theorem mollifiedGradients : mollifiedGradientStmt :=
  Deductions.Results.mollifiedGradients

/-- Lemma 4.16. The fourth moment of the local pairing. -/
theorem localPairing : pairingStmt :=
  Deductions.Results.localPairing

/-- The projected difference of the two stationary gradients (Step 1 of
Proposition 5.1). -/
theorem difference : projectedDifferenceStmt :=
  Deductions.Results.difference

/-- The first variation in the new shells (Step 2 of Proposition 5.1). -/
theorem variation : firstVariationStmt :=
  Deductions.Results.variation

/-- The remainder after the first variation (Step 3 of Proposition 5.1). -/
theorem secondOrder : remainderStmt :=
  Deductions.Results.secondOrder

/-- The equation averaged over the new shells (Step 4 of Proposition 5.1). -/
theorem averagedEquation : conditionalEquationStmt :=
  Deductions.Results.averagedEquation

/-- The averaged gradient (Step 4 of Proposition 5.1). -/
theorem averagedGradient : conditionalGradientStmt :=
  Deductions.Results.averagedGradient

/-- Proposition 5.1. Adding a block of shells to the cutoff field. -/
theorem addingBlock : addingShellsStmt :=
  Deductions.Results.addingBlock

/-- Proposition 5.3. The local pairing across a block of shells. -/
theorem pairingAcrossBlock : localBlockStmt :=
  Deductions.Results.pairingAcrossBlock

/-- Proposition 2.4. The contraction of the sensitivity across a block of shells. -/
theorem contraction : Interfaces.Contract.contractionStmt :=
  Deductions.Results.blockContraction

end SpontaneousStochasticity.BlockExpansion
