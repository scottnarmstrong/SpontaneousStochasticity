module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.CurrentResults.Interfaces.Yaglom
import SpontaneousStochasticity.Cellpair.TrialEnergy
import SpontaneousStochasticity.Cellpair.GradientMean
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit
import SpontaneousStochasticity.Current.DyadicIndex
import SpontaneousStochasticity.Interfaces.Current
import Mathlib.Topology.Algebra.Module.Basic
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Current.Mollification
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import SpontaneousStochasticity.Interfaces.Scalar
import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
import SpontaneousStochasticity.Statements.Defs.DirichletTrial
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Homogenization.Sobolev.H1.Algebra.H10Function
import SpontaneousStochasticity.Smoothrate.ViscousOperator
import SpontaneousStochasticity.BlockExpansion.Main
import SpontaneousStochasticity.Interfaces.Contract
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
import SpontaneousStochasticity.Interfaces.Autocorr
import SpontaneousStochasticity.Interfaces.Chain
import SpontaneousStochasticity.Interfaces.Closed
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Interfaces.Gridselect
import SpontaneousStochasticity.Interfaces.Selectroot
import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Autocorr.Annealed
import SpontaneousStochasticity.Chain.Annealed
import SpontaneousStochasticity.Chain.Limit
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.KBridge.Occupation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import SpontaneousStochasticity.Interfaces.Smoothrate
import SpontaneousStochasticity.Pairing.ClosedMapL2
import Mathlib.Algebra.BigOperators.Fin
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
import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy
import SpontaneousStochasticity.Strongrate.SampleBounds
import Homogenization.Geometry.TriadicPartition
import Homogenization.Geometry.CubeMeasure
import SpontaneousStochasticity.Resolvent.Killed.Operator
import Mathlib.Basic.ENNReal.BigOperators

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
import SpontaneousStochasticity.Cellpair.GeometricSum
import SpontaneousStochasticity.Cellpair.OpenTelescope
import SpontaneousStochasticity.Gauge.Covariance
import Homogenization.Sobolev.Foundations.DifferenceQuotient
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
import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.EuclideanProjection.Extension
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Blocks.Fields
import SpontaneousStochasticity.Blocks.FieldClass
import SpontaneousStochasticity.EuclideanProjection.Exhaustion
import SpontaneousStochasticity.Grad.PotentialSpace
import SpontaneousStochasticity.Shell.Restrictions
import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Grad.StationaryFluxResponse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import SpontaneousStochasticity.Compare.Fields
import SpontaneousStochasticity.Compare.Clipping
import SpontaneousStochasticity.EuclideanProjection.CompactTests
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Blocks.RestrictionIndependence
import SpontaneousStochasticity.Blocks.ValueMoments
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import SpontaneousStochasticity.Compare.Estimates
import Homogenization.Probability.IndependentSums.WeakOrlicz
import SpontaneousStochasticity.Blocks.ShellScale
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import SpontaneousStochasticity.Energyform.Cutoff
import SpontaneousStochasticity.Energyform.Resolvent
import SpontaneousStochasticity.Energyform.TestExtension
import SpontaneousStochasticity.Gain.ActiveVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Algsuperdiff.Section5.Support.SmallGammaRpow
import Mathlib.Tactic.FunProp
import SpontaneousStochasticity.Grad.SkewFieldFlux
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Tactic.NormNum
import Homogenization.Geometry.SignedPermutation
import SpontaneousStochasticity.Gain.PotentialOperator
import Homogenization.Probability.RegCoeffField.Endomorphisms
import SpontaneousStochasticity.Grad.StationarySmoothing
import Homogenization.Probability.OriginCubeSymmetry
import SpontaneousStochasticity.Scalar.Orbits
import SpontaneousStochasticity.Scalar.Scalar
import SpontaneousStochasticity.Scalar.StrongLimit
import SpontaneousStochasticity.Scalar.Uniqueness
import SpontaneousStochasticity.Killedgraph.Operator
import SpontaneousStochasticity.Killedgraph.PathKernel
import SpontaneousStochasticity.Interfaces.Stopped
import SpontaneousStochasticity.Killedgraph.Continuity
import SpontaneousStochasticity.Killedgraph.Density
import SpontaneousStochasticity.Killedgraph.Laplace
import SpontaneousStochasticity.Killedgraph.Occupation
import SpontaneousStochasticity.Killedgraph.Selected
import SpontaneousStochasticity.Stopped.Mixture
import SpontaneousStochasticity.Stopped.Terminal
import SpontaneousStochasticity.Stopped.Bounds
import SpontaneousStochasticity.Stopped.Endpoint
import SpontaneousStochasticity.Stopped.Laplace
import SpontaneousStochasticity.Stopped.Exhaustion
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import MarkovProcess
import SpontaneousStochasticity.Killedgraph.Dirichlet
import SpontaneousStochasticity.Twoform.Adjoint
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.DomainTheorem.Subcritical
import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.DissipationTheorem.PathFamilies
import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
import SpontaneousStochasticity.Statements.Defs.Yaglom.OccupationIntegral
import SpontaneousStochasticity.Statements.Defs.Yaglom.TotalDissipation
import SpontaneousStochasticity.Coverage.Stationary.Mean
import SpontaneousStochasticity.Coverage.Stationary.Limit
import SpontaneousStochasticity.Killedgraph.Generator
import SpontaneousStochasticity.Deductions.Compact.StrongLimit
import SpontaneousStochasticity.Energyform.WeakOperators
import Homogenization.Sobolev.H1.BasicLemmas
import SpontaneousStochasticity.Statements.Defs.Yaglom.IsCurrentPair
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Yaglom.Current.Pairing
import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.Close.FluxLocality
import SpontaneousStochasticity.Cellprob.CellEvent
import SpontaneousStochasticity.Domain.ViscousCurrent
import SpontaneousStochasticity.Domain.ViscousEnergy
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Domain.CutoffDerivative
import SpontaneousStochasticity.Domain.WeakGradientLimit
import SpontaneousStochasticity.Endpoint.FrozenMultiplier
import SpontaneousStochasticity.Domain.Close.FluxContinuity
import SpontaneousStochasticity.Domain.Close.SkewLimit
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SpontaneousStochasticity.Domain.Close.MolecularLimit
import SpontaneousStochasticity.Domain.Close.ViscousCutoff
import SpontaneousStochasticity.Domain.Close.FluxTestSum
import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalDissipation
import SpontaneousStochasticity.Domain.Close.DefectLimit
import SpontaneousStochasticity.Yaglom.Defect.Common
import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowBuffer
import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowGrad
import SpontaneousStochasticity.Statements.Defs.Yaglom.Increment
import SpontaneousStochasticity.Statements.Defs.Yaglom.SepBall
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density
import SpontaneousStochasticity.Domain.Close.SmoothMultiplier
import Mathlib.Topology.MetricSpace.Thickening
import SpontaneousStochasticity.Domain.Close.MollifiedBalance
import SpontaneousStochasticity.Domain.Close.PotentialBounds
import SpontaneousStochasticity.Domain.CutoffL2
import SpontaneousStochasticity.Domain.Close.GradientTest
import SpontaneousStochasticity.Domain.Close.LocalCells
import Homogenization.Sobolev.L2Ambient
import SpontaneousStochasticity.Domain.Close.LocalProjection
import SpontaneousStochasticity.Domain.Close.LocalScaleSum
import SpontaneousStochasticity.DomConst.Connected
import SpontaneousStochasticity.Statements.Defs.Yaglom.HasWeakDivergence
import SpontaneousStochasticity.Yaglom.Local.SmoothOrbit
import SpontaneousStochasticity.Yaglom.Local.WeakDivergence
import SpontaneousStochasticity.Yaglom.Local.Sobolev
import SpontaneousStochasticity.Yaglom.SmoothBalance.Autocorrelation
import SpontaneousStochasticity.Yaglom.Surface.Basic
import SpontaneousStochasticity.Energyform.EnergyIdentity
import Mathlib.MeasureTheory.Group.Integral

/-! # Cell bounds, the killed adjoint, generator currents and the translated-source balance -/

public section

namespace SpontaneousStochasticity.CurrentResults

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory Set TopologicalSpace Yaglom
open Interfaces.Closed Interfaces.Event Interfaces.Killedgraph Interfaces.Oplimit
open scoped Distributions ENNReal Topology

variable {d : ℕ}

section Lattice

open Cellpair Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence

/-- Lemma 10.1 on lattice cells, including the root. The current has arbitrary
normal trace and the second constant can be taken to be the square root of d. -/
theorem latticeCellEstimate [NeZero d] {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (k : OmegaReg d γ) (ν : PosReal) (Q : Homogenization.TriadicCube d)
    {K a : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hc : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
      Cellprob.cellCostAt hg k R.scale (cubeCenter R) ν ≤ K * cubeScaleFactor R ^ (-a))
    (v : H1Function (openCubeSet Q))
    (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d))) :
    currentEnergy hg k ν v j < ⊤ ∧
      Real.sqrt (cubeVolume Q) * ‖HilbertVec.ofVec (volumeAverageVec (openCubeSet Q) v.grad)‖ ≤
        Real.sqrt K * cubeScaleFactor Q ^ (-a / 2) * Real.sqrt (currentEnergy hg k ν v j).toReal +
          Real.sqrt (d : ℝ) * K * cubeScaleFactor Q ^ (1 - a) * ‖j.1.2‖ := by
  let A := anchoredCellCoeff hg k (cubeDomain Q) ν false
  let X : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
  let E := doubledBlockPairingIntegrand (cubeDomain Q) A X X
  have hJ : MemVectorL2 (openCubeSet Q) X.flux :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp j.1.1)
  have hi : IntegrableOn E (openCubeSet Q) volume :=
    integrableOn_doubledBlockPairingIntegrand A v.grad_memVectorL2 hJ v.grad_memVectorL2 hJ
  have hn : 0 ≤ᵐ[volume.restrict (openCubeSet Q)] E :=
    A.aeElliptic.mono fun x hx => blockMatrixOfCoeff_quadratic_nonneg hx (X.eval x)
  have hE : currentEnergy hg k ν v j = ENNReal.ofReal (∫ x in openCubeSet Q, E x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    exact currentEnergy_eq_cellpair_lintegral hg k (cubeDomain Q) ν v j
  have hw : ‖j.1.2‖ = Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2) := by
    have hh := L2.inner_def (𝕜 := ℝ) j.1.2 j.1.2
    rw [real_inner_self_eq_norm_sq] at hh
    simp only [Real.inner_apply, ← pow_two] at hh
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hh)
  rw [hE, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), hw]
  refine ⟨ENNReal.ofReal_lt_top, sqrt_volume_mul_norm_cellpair_gradient_mean_le hg k Q ν false
    hK ha ha' ?_ v j⟩
  intro n R hR
  rw [← Cellprob.cellCostAt_eq_signed_cellCost]
  exact hc n R hR

end Lattice

private theorem adjoint_graph_of_resolvent
    {L Lr : Vec d → PathLaw d} {Q : Opens (Vec d)}
    {R : ScalarL2 (Q : Set (Vec d)) →L[ℝ] ScalarL2 (Q : Set (Vec d))}
    (hR : ∀ f u, isKilledGraphResolvent L Q 1 f u ↔ u = R f)
    (hS : ∀ f u, isKilledGraphResolvent Lr Q 1 f u ↔ u = R.adjoint f)
    (z y : ScalarL2 (Q : Set (Vec d))) :
    HasPathGeneratorValue Lr Q z y ↔ AdjointValue L Q z y := by
  simp only [isKilledGraphResolvent, one_smul] at hR hS
  have he := hS (z - y) z
  rw [sub_sub_cancel] at he
  rw [he]
  constructor
  · intro hz x v hx
    have hu := hR (x - v) x
    rw [sub_sub_cancel] at hu
    have h := congrArg (fun a => inner ℝ a (x - v)) hz
    rw [ContinuousLinearMap.adjoint_inner_left, ← hu.mp hx, inner_sub_right, inner_sub_left] at h
    linarith only [h]
  · intro hz
    apply ext_inner_right ℝ
    intro f
    have h := hz (R f) (R f - f) ((hR f (R f)).mpr rfl)
    rw [inner_sub_right] at h
    rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, ← h, sub_sub_cancel]

end SpontaneousStochasticity.CurrentResults
