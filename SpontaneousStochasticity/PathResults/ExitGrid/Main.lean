module

public import SpontaneousStochasticity.PathResults.Interfaces.Events
import SpontaneousStochasticity.Interfaces.Autocorr
import SpontaneousStochasticity.Interfaces.Chain
import SpontaneousStochasticity.Interfaces.Closed
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Interfaces.Gridselect
import SpontaneousStochasticity.Interfaces.Selectroot
import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.BlockExpansion.Main
import SpontaneousStochasticity.Interfaces.Contract
import SpontaneousStochasticity.Autocorr.Annealed
import SpontaneousStochasticity.Chain.Annealed
import SpontaneousStochasticity.Chain.Limit
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.KBridge.Occupation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import SpontaneousStochasticity.Interfaces.Bilinear
import SpontaneousStochasticity.Interfaces.Iterate
import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Diffres.Viscosity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Newton.NewtonianField
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Bilinear.LocalEnergy
import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Bilinear.LoadContinuity
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Interfaces.Common
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpontaneousStochasticity.ABKHomogenization.Homogenization
import Mathlib.MeasureTheory.Measure.Basic
import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Bilinear.InteriorScales
import SpontaneousStochasticity.Holderlocal.ClosedRepresentative
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PenalizedBoundaryComparison
import SpontaneousStochasticity.ABKHomogenization.UpperShells
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.SkewTransfer
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Perturb.SmoothLoad
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import SpontaneousStochasticity.ABKHomogenization.UpperShellSize
import SpontaneousStochasticity.Bilinear.CutoffDatum
import Homogenization.CoarseGraining.Definitions
import SpontaneousStochasticity.Bilinear.UpperShellDivergence
import Mathlib.Analysis.Calculus.FDeriv.Mul
import SpontaneousStochasticity.Bilinear.UpperShellMoment
import SpontaneousStochasticity.Bilinear.DepthFactors
import SpontaneousStochasticity.Bilinear.PairFactorMoments
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Gauge.Cutoff
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import SpontaneousStochasticity.Statements.Defs.OpenCube
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Homogenization.Deterministic.CoarseCaccioppoli.EnergyBridge.QuantitativeCutoff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import SpontaneousStochasticity.CutoffRegularity.Regularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SpontaneousStochasticity.Statements.Defs.ShellLaw
import Mathlib.MeasureTheory.Measure.Prod
import SpontaneousStochasticity.Bilinear.PowerIntegral
import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.CutoffAdmission
import SpontaneousStochasticity.Fixed.DefectInterface
import SpontaneousStochasticity.Fixed.EllipticityMoment
import SpontaneousStochasticity.Defect.FieldGauges
import SpontaneousStochasticity.Defect.Transpose
import SpontaneousStochasticity.Iterate.BlockCount
import SpontaneousStochasticity.ABKHomogenization.ActiveScale
import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.Relative
import SpontaneousStochasticity.Iterate.Ratio
import Mathlib.Tactic.Linarith
import SpontaneousStochasticity.Pairing.RandomScore
import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Pairing.HolderBounds
import SpontaneousStochasticity.Iterate.HalfOrder
import Homogenization.Book.Ch03.Definitions
import Homogenization.Besov.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Homogenization.Sobolev.Foundations.PoincareLpIntegral
import SpontaneousStochasticity.FractionalCaccioppoli.RateBase
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import SpontaneousStochasticity.Pairing.ObjectiveBound
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Iterate.SensitivityBase
import Mathlib.Analysis.Complex.ExponentialBounds
import SpontaneousStochasticity.Interfaces.Smoothrate
import SpontaneousStochasticity.Pairing.ClosedMapL2
import Mathlib.Algebra.BigOperators.Fin
import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
import SpontaneousStochasticity.Statements.Defs.DirichletTrial
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Homogenization.Sobolev.H1.Algebra.H10Function
import SpontaneousStochasticity.Closed.DyadicTails
import SpontaneousStochasticity.Resolvent.Killed.SampleExtension
import SpontaneousStochasticity.Resolvent.Killed.Iterated
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import SpontaneousStochasticity.Resolvent.Killed.Representative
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
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryLocalRepresentative
import SpontaneousStochasticity.Resolvent.Killed.LocalUniformLimit
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Closed.DiscountStability
import SpontaneousStochasticity.Iterlip.Single
import Mathlib.Data.List.Forall2
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import SpontaneousStochasticity.Closed.Transport
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.Real.Lemmas
import SpontaneousStochasticity.Closed.BoundedIterate
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import SpontaneousStochasticity.Closed.StrongL2
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import SpontaneousStochasticity.Smoothrate.ViscousOperator
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import SpontaneousStochasticity.Smoothrate.ViscousAdjoint
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Ergodic.Triadic
import Homogenization.Besov.Poincare.Projection
import SpontaneousStochasticity.Cellpair.FractionalProjection
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NoncommRing
import SpontaneousStochasticity.Strongrate.DepthMoment
import SpontaneousStochasticity.Strongrate.NewtonLoad
import SpontaneousStochasticity.Strongrate.ResolventLoad
import SpontaneousStochasticity.ABKHomogenization.Size
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import SpontaneousStochasticity.Shell.Actions
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Homogenization.Multiscale.NormalizedNorms
import Homogenization.Sobolev.L2Ambient
import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy
import SpontaneousStochasticity.Strongrate.SampleBounds
import Homogenization.Geometry.TriadicPartition
import Homogenization.Geometry.CubeMeasure
import SpontaneousStochasticity.Resolvent.Killed.Operator
import Mathlib.Basic.ENNReal.BigOperators
import SpontaneousStochasticity.Twoform.Adjoint

import SpontaneousStochasticity.Twoform.Coupled
import SpontaneousStochasticity.Twoform.EnergySpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Interfaces.Invariance
import SpontaneousStochasticity.Interfaces.Killedgraph
import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import Mathlib.MeasureTheory.Measure.GiryMonad
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Interfaces.Lpselect
import SpontaneousStochasticity.LimitSelection.CubeData
import SpontaneousStochasticity.LimitSelection.Measurability
import SpontaneousStochasticity.LimitSelection.Compactness
import SpontaneousStochasticity.Pathtest.Tests
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Data.PNat.Basic
import SpontaneousStochasticity.Classical.Laplace
import Mathlib.MeasureTheory.Integral.Prod
import MarkovProcess
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Compact
import SpontaneousStochasticity.Viscous.Tests.Basic
import SpontaneousStochasticity.Viscous.Tests.Gaps
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SpontaneousStochasticity.LimitSelection.ViscousIterate

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences
import Mathlib.Topology.Ultrafilter
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Analytic.Binomial
import SpontaneousStochasticity.Current.TrialForm
import SpontaneousStochasticity.Current.HolderPairing
import SpontaneousStochasticity.Statements.Defs.CurrentRelaxation
import Mathlib.Topology.Instances.ENNReal.Lemmas
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Current.Mollification
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import SpontaneousStochasticity.Cellprob.Factors
import Homogenization.Ambient.HilbertFinite
import Homogenization.Book.Ch02.MultiscaleEllipticity
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import SpontaneousStochasticity.Cellpair.Cost
import SpontaneousStochasticity.Cellpair.DoubledDensity
import SpontaneousStochasticity.Cellpair.CoarseComparison
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Cellpair.H1Projection
import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Cellpair.CellInequality
import SpontaneousStochasticity.Cellpair.CurrentRestriction
import SpontaneousStochasticity.Cellpair.FiniteMinkowski
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit
import SpontaneousStochasticity.Cellpair.GeometricSum
import SpontaneousStochasticity.Cellpair.OpenTelescope
import SpontaneousStochasticity.Cellpair.TrialEnergy
import SpontaneousStochasticity.Gauge.Covariance
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import SpontaneousStochasticity.Current.DyadicIndex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Cauchy
import SpontaneousStochasticity.Current.StreamTest
import SpontaneousStochasticity.Current.WeakBounds
import SpontaneousStochasticity.Current.Divergence
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Trace.Extension
import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import SpontaneousStochasticity.CurrentOperatorLimit.FourierGradient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
import Homogenization.Book.Ch02.DoubledResponse
import SpontaneousStochasticity.Cellpair.ViscousDensity
import Homogenization.CoarseGraining.ThetaEllipticity
import SpontaneousStochasticity.Cellpair.GradientMean
import SpontaneousStochasticity.Cellpair.FractionalVectorProjection
import SpontaneousStochasticity.Cellpair.SchwartzParts
import SpontaneousStochasticity.Fractional.FrozenDuality
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import Mathlib.Topology.Algebra.Order.Field
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.SelectionGrid.Hull
import Mathlib.Analysis.SpecialFunctions.Exp
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.Classical.Tightness
import MarkovProcess.Path.Exhaustion
import SpontaneousStochasticity.Contain.Oscillation
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Contain.HalfCube
import SpontaneousStochasticity.Contain.DecayArithmetic
import SpontaneousStochasticity.Contain.MoserLocal
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import Mathlib.Topology.UniformSpace.CompactConvergence
import MarkovProcess.Path.ExitTimeShift
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import SpontaneousStochasticity.Tight.GridSelection
import SpontaneousStochasticity.Modulus.StreamBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.TimeGrid
import Mathlib.Data.Finset.Lattice.Fold
import SpontaneousStochasticity.Invariance.Exhaustion
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Order.MonotoneConvergence
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Markov.PathRestart
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import SpontaneousStochasticity.Reversal.Evaluation
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma
import SpontaneousStochasticity.Viscous.Assembly.Law
import SpontaneousStochasticity.Invariance.ViscousContinuity
import SpontaneousStochasticity.Markov.TestError
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Markov.PathMeasurability
import SpontaneousStochasticity.Scale.Path
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import SpontaneousStochasticity.Invariance.WholeSpaceL2
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import SpontaneousStochasticity.Markov.FiniteRestart
import MarkovProcess.Restart.CountableStoppingRestartMeasure
import MarkovProcess.Path.StoppingTimeDyadicCeiling
import Mathlib.Probability.Kernel.MeasurableLIntegral
import SpontaneousStochasticity.Killedgraph.Kernel
import SpontaneousStochasticity.Statements.Defs.PathTransition
import MarkovProcess.Kernel.Lp
import SpontaneousStochasticity.Markov.DualityCube
import Mathlib.Topology.TietzeExtension
import SpontaneousStochasticity.Markov.LaplacePairing
import MarkovProcess.Path.ExitTime
import SpontaneousStochasticity.SelectionGrid.Scales
import SpontaneousStochasticity.Markov.UniformDecay
import SpontaneousStochasticity.Occupation.Identification
import SpontaneousStochasticity.SelectionGrid.GridEvent
import SpontaneousStochasticity.TailsTheorem.Carrier
import SpontaneousStochasticity.TailsTheorem.Quenched
import SpontaneousStochasticity.Interfaces.Exitlimit
import SpontaneousStochasticity.Exitlimit.Centered
import SpontaneousStochasticity.Interfaces.Pathmod
import SpontaneousStochasticity.Viscous.Exist.Occupation
import SpontaneousStochasticity.Brown.Forcing
import SpontaneousStochasticity.Viscous.Data.Freezing
import SpontaneousStochasticity.Statements.Defs.PathLaw
import SpontaneousStochasticity.Killedlimit.GoodSides
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import SpontaneousStochasticity.Viscous.Exist.Representative
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartResolventAlgebra
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartGreenLimit
import SpontaneousStochasticity.Killedlimit.Identification
import SpontaneousStochasticity.Energyform.CubeLimits
import SpontaneousStochasticity.Exitcont.Continuity
import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
import SpontaneousStochasticity.PathModulus.Hitting
import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Measure.Continuity
import SpontaneousStochasticity.PathModulus.BallInvariance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import SpontaneousStochasticity.PathModulus.TimeScale
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.TriadicLattice
import SpontaneousStochasticity.PathModulus.Restart
import SpontaneousStochasticity.PathModulus.FutureLaw
import SpontaneousStochasticity.PathModulus.ScaleBounds
import SpontaneousStochasticity.PathModulus.InvertScale
import SpontaneousStochasticity.PathModulus.HolderFromLog
import SpontaneousStochasticity.PathModulus.PolarityTransfer
import SpontaneousStochasticity.Interfaces.Blocksetup
import Algsuperdiff.Section4.Provider.Homogenization.HomCGFinalGagliardo
import Algsuperdiff.Section5.Provider.DivergenceContraction
import Algsuperdiff.Section5.Support.BallAverageRepresentative
import SpontaneousStochasticity.Threshold.Smallness
import Algsuperdiff.Section5.Support.AuxiliaryScale
import SpontaneousStochasticity.Goodexit.Scales
import SpontaneousStochasticity.Threshold.Tails
import SpontaneousStochasticity.Threshold.Moments
import SpontaneousStochasticity.Goodexit.Admissible
import Algsuperdiff.Section5.Support.DisplacementScale
import SpontaneousStochasticity.PathResults.ExitGrid.Events
import SpontaneousStochasticity.PathResults.ExitGrid.Estimates
import SpontaneousStochasticity.PathResults.ExitGrid.Paths

/-! # A common exit grid for the two viscous path families -/

public section

namespace SpontaneousStochasticity.PathResults.ExitGrid

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Tight
open scoped ENNReal NNReal Topology

variable {d : ℕ} {γ c : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1 / 32}
  {P : ProbabilityMeasure (ShellSequence d)} {A : ExitEvents d} {k : ℕ → ℕ}

/-- Both conclusions hold at every regular sample that belongs to the
eventual grids of radius index three. -/
theorem bounds_on_grid (hc : 0 < c)
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    {C : ℝ} (hC : ∀ᶠ N in atTop, (3 : ℝ) ^ (k N) ≤ C * N)
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    {B : Set (ShellSequence d)} (j : OmegaReg d γ) (hj : j.1 ∈ gridEvent B A k) :
    gridBounds hd hg c k j := by
  intro neg V
  constructor
  · intro K hK T hT
    filter_upwards [eventual_bounds hc hk hC hA hj T hT, compact_inclusion hK]
      with N hN hK'
    obtain ⟨b, hb, h⟩ := hN
    refine ⟨b, hb, ?_⟩
    intro ν hν x hx
    obtain ⟨hl, hs⟩ := h neg ν hν
    exact modulus_bound (grid_time_pos γ hc N (k N)) hl hs (hK' hx)
  · intro R _ T hT
    apply far_field hd R T
    filter_upwards [eventual_bounds hc hk hC hA hj T hT] with N hN
    obtain ⟨b, hb, h⟩ := hN
    exact ⟨b, hb, fun ν hν => (h neg ν hν).1⟩

private theorem selection_of_exits [NeZero d] {B : Set (ShellSequence d)}
    (hB : Interfaces.Closed.isClosedCubeEvent hd hg P B)
    {a : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (hca : c ≤ a)
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    (hex : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        ∃ E, isSmallViscosityExitEvent hd hg P a m n z E) :
    ∃ A, selectionGrid hd hg P c k B A := by
  choose! E hE using hex
  let A : ExitEvents d := fun m n z => E m n z ∩ B
  have hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z) :=
    fun m n h z hz => restrict_exit_event hB.1 hB.2.1 hca (hE m n h z hz)
  obtain ⟨hm, hp, C, hC⟩ := grid_probability hB.1 hB.2.1 hc hk hA
  exact ⟨A, hB, fun m n h z hz => ⟨inter_subset_right, hA m n h z hz⟩,
    hm, hp, bounds_on_grid hc.1 hk hC hA⟩

end SpontaneousStochasticity.PathResults.ExitGrid
