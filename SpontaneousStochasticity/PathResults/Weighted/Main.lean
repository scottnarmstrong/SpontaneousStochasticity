module

public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
import SpontaneousStochasticity.Resolvent.Energy
import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.PathResults.Weighted.Products
import Homogenization.Sobolev.Truncation.Basic
import SpontaneousStochasticity.PathResults.Weighted.Boundary
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Homogenization.Ambient.CoefficientField
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.PathResults.Weighted.Restriction
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Representative
import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Interfaces.Gridselect
import SpontaneousStochasticity.Interfaces.Invariance
import SpontaneousStochasticity.Interfaces.Killedgraph
import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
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
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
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
import SpontaneousStochasticity.Energyform.Resolvent

/-! # Weighted energy identity and lower bound for viscous resolvents -/

public section

namespace SpontaneousStochasticity.PathResults.Weighted

open Homogenization MeasureTheory Filter Set DivergenceFormProcess.Form Resolvent
open scoped ENNReal

/-- A bounded scalar load has a continuous Dirichlet representative extended
by zero to the whole space. The skew stream can have either sign. -/
theorem exists_weight {d : ℕ} [NeZero d] (hd : 2 ≤ d) (z : Vec d) {r ν c : ℝ}
    (hr : 0 < r) (hν : 0 < ν) (hc : 0 ≤ c)
    {k : CoeffField d} (hk : ∀ x, matTranspose (k x) = -k x) (hkc : Continuous k)
    {η : Vec d → ℝ} (hη : MemLp η ∞ (volume.restrict (openCube z r))) :
    ∃ W, represents (openCube z r) ν c k η W := by
  classical
  let Q := openCube z r
  have hQ := killed_openCube_domain z r
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hη₂ : MemLp η 2 (volume.restrict Q) := hη.mono_exponent le_top
  let f : ScalarL2 Q := hη₂.toLp η
  obtain ⟨_, hA⟩ := killed_exists_viscous_ellipticity hQ hν hk hkc.continuousOn
  obtain ⟨w, _, he⟩ := killedResolventLinear_exists_lift hQ hν hc hA f
  have ha : (fun x => f x - c * w x) =ᵐ[volume.restrict Q] (fun x => η x - c * w x) := by
    filter_upwards [hη₂.coeFn_toLp] with x hx
    exact congrArg (· - c * w x) hx
  have he' : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
      (fun x => η x - c * w x) w.toH1Function := by
    refine ⟨he.1.ae_eq ha, fun t => (he.2 t).trans ?_⟩
    exact integral_congr_ae (ha.mono fun x hx => congrArg (· * t x) hx)
  obtain ⟨v, hz, hv⟩ := killedWeak_discounted_boundary_rep hd z hr hν hc
    (continuous_const.add hkc).measurable hk hkc.continuousOn hη he'
  let W (x : Vec d) := if hx : x ∈ closure Q then v ⟨x, hx⟩ else 0
  have hval (x) (hx : x ∈ closure Q) : W x = v ⟨x, hx⟩ := dite_eq_left hx
  have hzero (x) (hx : x ∉ Q) : W x = 0 := by
    by_cases h : x ∈ closure Q
    · exact (hval x h).trans (hz _ hx)
    · exact dite_eq_right h
  refine ⟨W, ?_, hzero, w, ?_, he'⟩
  · have hin : ContinuousOn W (closure Q) := by
      refine continuousOn_iff_continuous_domRestrict.2 (v.continuous.congr ?_)
      exact fun x => (hval x x.property).symm
    have hout : ContinuousOn W Qᶜ := continuousOn_const.congr (fun x hx => hzero x hx)
    have hcover : closure Q ∪ Qᶜ = univ := eq_univ_of_forall fun x =>
      or_iff_not_imp_right.mpr fun h => subset_closure (not_not.mp h)
    exact continuousOn_univ.mp (hcover ▸ hin.union_of_isClosed hout isClosed_closure
      hQ.isOpen.isClosed_compl)
  · filter_upwards [hv, ae_restrict_mem hQ.isOpen.measurableSet] with x hx hxQ
    exact (hx (subset_closure hxQ)).trans (hval x _).symm

end SpontaneousStochasticity.PathResults.Weighted
