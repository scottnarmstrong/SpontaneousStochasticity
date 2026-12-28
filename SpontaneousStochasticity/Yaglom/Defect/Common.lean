module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalDissipation
public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Yaglom.Current.Pairing
import SpontaneousStochasticity.Statements.Defs.Yaglom.IsCurrentPair
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
import SpontaneousStochasticity.Interfaces.Closed
import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
import SpontaneousStochasticity.Statements.Defs.Yaglom.OccupationIntegral
import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
import SpontaneousStochasticity.Statements.Defs.Yaglom.TotalDissipation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Coverage.Stationary.Mean
import SpontaneousStochasticity.Coverage.Stationary.Limit
import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Interfaces.Gridselect
import SpontaneousStochasticity.Interfaces.Invariance
import SpontaneousStochasticity.Interfaces.Killedgraph
import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Shell.Actions
import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Interfaces.Lpselect
import SpontaneousStochasticity.LimitSelection.CubeData
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Closed.BoundedIterate
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Measure.OpenPos
import SpontaneousStochasticity.LimitSelection.Measurability
import SpontaneousStochasticity.LimitSelection.Compactness
import SpontaneousStochasticity.Pathtest.Tests
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Data.PNat.Basic
import SpontaneousStochasticity.Classical.Laplace
import Mathlib.MeasureTheory.Integral.Prod
import MarkovProcess
import SpontaneousStochasticity.Statements.Defs.OpenCube
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Compact
import SpontaneousStochasticity.Viscous.Tests.Basic
import SpontaneousStochasticity.Viscous.Tests.Gaps
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SpontaneousStochasticity.LimitSelection.ViscousIterate

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences
import Mathlib.Topology.Ultrafilter
import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
import SpontaneousStochasticity.Statements.Defs.DirichletTrial
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Homogenization.Sobolev.H1.Algebra.H10Function
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Analytic.Binomial
import SpontaneousStochasticity.Current.TrialForm
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import SpontaneousStochasticity.Twoform.Coupled
import SpontaneousStochasticity.Twoform.EnergySpace
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import SpontaneousStochasticity.Current.HolderPairing
import SpontaneousStochasticity.Statements.Defs.CurrentRelaxation
import Mathlib.Analysis.SpecificLimits.Basic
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
import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Cellpair.CellInequality
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Cellpair.CurrentRestriction
import SpontaneousStochasticity.Cellpair.FiniteMinkowski
import Homogenization.Besov.Poincare.Projection
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpontaneousStochasticity.Cellpair.GeometricSum
import Mathlib.Analysis.SpecificLimits.Normed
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
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Closed.StrongL2
import SpontaneousStochasticity.Strongrate.SampleBounds
import Mathlib.Analysis.Calculus.MeanValue
import SpontaneousStochasticity.Current.Divergence
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Smoothrate.ViscousOperator
import SpontaneousStochasticity.Trace.Extension
import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import SpontaneousStochasticity.CurrentOperatorLimit.FourierGradient
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import Homogenization.Book.Ch02.DoubledResponse
import SpontaneousStochasticity.Cellpair.ViscousDensity
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import Homogenization.CoarseGraining.ThetaEllipticity
import SpontaneousStochasticity.Cellpair.GradientMean
import SpontaneousStochasticity.Cellpair.FractionalVectorProjection
import SpontaneousStochasticity.Cellpair.SchwartzParts
import SpontaneousStochasticity.Fractional.FrozenDuality
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Smoothrate.ViscousAdjoint
import SpontaneousStochasticity.Interfaces.Smoothrate
import SpontaneousStochasticity.Diffres.Viscosity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import SpontaneousStochasticity.Ergodic.Triadic
import SpontaneousStochasticity.Cellpair.FractionalProjection
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NoncommRing
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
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
import SpontaneousStochasticity.Resolvent.MaxPrinciple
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
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.SelectionGrid.Scales
import SpontaneousStochasticity.Markov.UniformDecay
import SpontaneousStochasticity.Occupation.Identification
import SpontaneousStochasticity.SelectionGrid.GridEvent
import SpontaneousStochasticity.TailsTheorem.Carrier
import SpontaneousStochasticity.Chain.Annealed
import SpontaneousStochasticity.TailsTheorem.Quenched
import SpontaneousStochasticity.Interfaces.Exitlimit
import SpontaneousStochasticity.Exitlimit.Centered
import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.Energyform.Resolvent
import SpontaneousStochasticity.DissipationTheorem.PathFamilies
import SpontaneousStochasticity.Killedgraph.Generator
import SpontaneousStochasticity.DomainTheorem.Subcritical
import SpontaneousStochasticity.Energyform.EnergyIdentity
import SpontaneousStochasticity.Deductions.Compact.StrongLimit
import SpontaneousStochasticity.Killedgraph.Dirichlet
import SpontaneousStochasticity.Interfaces.Pathmod
import SpontaneousStochasticity.Killedgraph.Continuity
import SpontaneousStochasticity.Killedgraph.Density
import SpontaneousStochasticity.Killedgraph.Laplace
import SpontaneousStochasticity.Killedgraph.Occupation
import SpontaneousStochasticity.Killedgraph.Selected
import SpontaneousStochasticity.PathModulus.FutureLaw
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Energyform.WeakOperators
import Homogenization.Sobolev.H1.BasicLemmas
import SpontaneousStochasticity.Interfaces.Bilinear
import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Interfaces.Scalar
import SpontaneousStochasticity.Pairing.ClosedMapL2
import SpontaneousStochasticity.Pairing.Basic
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
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryLocalRepresentative
import SpontaneousStochasticity.Resolvent.Killed.LocalUniformLimit
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import SpontaneousStochasticity.Closed.DiscountStability
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Iterlip.Single
import Mathlib.Data.List.Forall2
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import SpontaneousStochasticity.Closed.Transport
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import SpontaneousStochasticity.KBridge.Occupation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import SpontaneousStochasticity.Strongrate.DepthMoment
import SpontaneousStochasticity.Interfaces.Common
import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import SpontaneousStochasticity.Strongrate.NewtonLoad
import SpontaneousStochasticity.Strongrate.ResolventLoad
import SpontaneousStochasticity.ABKHomogenization.Size
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Homogenization.Multiscale.NormalizedNorms
import Homogenization.Sobolev.L2Ambient
import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy
import SpontaneousStochasticity.Statements.Defs.TriadicCube
import Homogenization.Geometry.TriadicPartition
import Homogenization.Geometry.CubeMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Base
import SpontaneousStochasticity.Resolvent.Killed.Operator
import Homogenization.CoarseGraining.Definitions
import Mathlib.Basic.ENNReal.BigOperators
import SpontaneousStochasticity.Twoform.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import SpontaneousStochasticity.Chain.Limit
import SpontaneousStochasticity.Energyform.Cutoff
import SpontaneousStochasticity.Energyform.TestExtension
import SpontaneousStochasticity.Scalar.Scalar
import SpontaneousStochasticity.Domain.Close.FluxLocality
import SpontaneousStochasticity.Cellprob.CellEvent
import SpontaneousStochasticity.Domain.ViscousCurrent
import SpontaneousStochasticity.Domain.ViscousEnergy
import SpontaneousStochasticity.Domain.CubeSubcritical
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

/-! # Window support, source integrability, and uniqueness of the local dissipation -/

public section

namespace SpontaneousStochasticity.Yaglom

open Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

variable {d : ℕ} {G : Opens (Vec d)}

theorem defect_windowGrad_zero (chi : 𝓓(G, ℝ)) (u : Vec d → ℝ)
    {x : Vec d} (hx : x ∉ tsupport (⇑chi)) : windowGrad chi u x = 0 := by
  funext i
  change u x * fderiv ℝ (⇑chi) x (basisVec i) = 0
  rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply, mul_zero]

theorem defect_one_interior_subset_tsupport (eta : 𝓓(G, ℝ)) :
    interior {x | eta x = 1} ⊆ tsupport (⇑eta) := by
  intro x hx
  apply subset_tsupport
  exact Function.mem_support.mpr (by rw [show eta x = 1 from interior_subset (s := {x | eta x = 1}) hx]; exact one_ne_zero)

theorem defect_source_integrable (chi : 𝓓(G, ℝ))
    (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) :
    IntegrableOn (fun x => chi x * u x * v x) (G : Set (Vec d)) := by
  obtain ⟨B, hB⟩ := chi.hasCompactSupport.exists_bound_of_continuous chi.continuous
  simpa only [IntegrableOn, mul_assoc, Pi.mul_apply] using
    ((Lp.memLp u).integrable_mul (Lp.memLp v)).bdd_mul
      chi.continuous.aestronglyMeasurable (.of_forall hB)

theorem defect_source_eq (chi : 𝓓(G, ℝ))
    (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) :
    (∫ x in (G : Set (Vec d)), chi x * u x * (u x - (u - v) x)) =
      ∫ x in (G : Set (Vec d)), chi x * u x * v x := by
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [hx, Pi.sub_apply, sub_sub_cancel]

theorem defect_dissipation_unique {gamma : ℝ} {k : Vec d → Mat d}
    {u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))} {chi : 𝓓(G, ℝ)} {D E : ℝ}
    (hD : IsLocalDissipation gamma k u v chi D) (hE : IsLocalDissipation gamma k u v chi E) :
    D = E := by
  obtain ⟨_, a, ha, rfl⟩ := hD
  obtain ⟨_, b, hb, rfl⟩ := hE
  rw [isCurrentPair_unique_proof gamma k u _ chi.hasCompactSupport _ a b ha hb]

end SpontaneousStochasticity.Yaglom
