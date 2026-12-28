module

import SpontaneousStochasticity.Deductions.Flux.Cutoff
import SpontaneousStochasticity.Deductions.Defect.FiniteRange
import SpontaneousStochasticity.Deductions.Slopes.Main
import SpontaneousStochasticity.Affine.OpenCubeExcess
import SpontaneousStochasticity.Affine.OpenCubeApproximation
public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Fixed.DefectInterface
import SpontaneousStochasticity.Fixed.UniformDepthTail
import SpontaneousStochasticity.Fixed.ShellDepth
import SpontaneousStochasticity.Grad.AffineRealization
import SpontaneousStochasticity.BlockExpansion.FluxTest.Main
import SpontaneousStochasticity.Deductions.Flux.Energy
import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.Grad.PotentialSpace
import SpontaneousStochasticity.Grad.SkewFieldFlux
import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert
import SpontaneousStochasticity.Statements.Defs.OpenCube
import Homogenization.Sobolev.CubeEmbedding.LimitFiniteP
import Homogenization.Sobolev.W1p.FiniteMeasureDowngrade
import SpontaneousStochasticity.FractionalNecas.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import SpontaneousStochasticity.Flux.WeakCompactness
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences
import SpontaneousStochasticity.Flux.Rescaling
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import SpontaneousStochasticity.Flux.LocalFields
import SpontaneousStochasticity.Ergodic.ShellStationarity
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
import SpontaneousStochasticity.Grad.AdjointField
import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding
import Homogenization.PDE.Harmonic
import SpontaneousStochasticity.Tiling.CubeCoordinates
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Fixed.ConcentricIteration
import SpontaneousStochasticity.Fixed.CorrectorOscillation
import SpontaneousStochasticity.Fixed.Depth
import SpontaneousStochasticity.Fixed.BaseEnergy
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Casts
import SpontaneousStochasticity.Fixed.FieldAdmission
import SpontaneousStochasticity.Fixed.PairEnergy
import SpontaneousStochasticity.Fixed.EnergyMoments
import SpontaneousStochasticity.Fixed.DepthCharacterization
import SpontaneousStochasticity.Fixed.DepthInterface

/-! # Base energy and normalized energy moments for cutoff and block fields -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Grad Interfaces.Fixed
open scoped ENNReal

/-- At each moment order, the tiling argument transfers the common base
energy estimate to every larger scale, normalized by the base diffusivity. -/
theorem fixedCutoffEnergyStmt_holds : fixedCutoffEnergyStmt :=
  Deductions.Slopes.fixedCutoffEnergy BlockExpansion.fluxTest
    (Deductions.Flux.stationaryGradients BlockExpansion.fluxTest
      Deductions.Flux.meanDefectResponse Deductions.Flux.cutoffDefectLimit)
    Deductions.Defect.finiteRangeDefect Affine.exists_openCube_fixed_cutoff_affine_excess
    Affine.exists_openCube_affine_corrector_decay

end SpontaneousStochasticity.Fixed
