module

public import SpontaneousStochasticity.Interfaces.Energyform
public import MarkovProcess.Semigroup.Resolvent
import SpontaneousStochasticity.Interfaces.Scalar
import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.EuclideanProjection.Extension
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Blocks.Fields
import SpontaneousStochasticity.Blocks.FieldClass
import SpontaneousStochasticity.EuclideanProjection.Exhaustion
import SpontaneousStochasticity.Grad.PotentialSpace
import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Shell.Restrictions
import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Grad.StationaryFluxResponse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import SpontaneousStochasticity.Compare.Fields
import SpontaneousStochasticity.Compare.Clipping
import SpontaneousStochasticity.EuclideanProjection.CompactTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Blocks.RestrictionIndependence
import SpontaneousStochasticity.Blocks.ValueMoments
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import SpontaneousStochasticity.Compare.Estimates
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Homogenization.Probability.IndependentSums.WeakOrlicz
import SpontaneousStochasticity.Blocks.ShellScale
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Energyform.Cutoff
import SpontaneousStochasticity.Energyform.Resolvent
import SpontaneousStochasticity.Energyform.TestExtension
import SpontaneousStochasticity.Gain.ActiveVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SpontaneousStochasticity.ABKHomogenization.Relative
import Algsuperdiff.Section5.Support.SmallGammaRpow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp
import SpontaneousStochasticity.Grad.SkewFieldFlux
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Homogenization.Geometry.SignedPermutation
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import SpontaneousStochasticity.Gain.PotentialOperator
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Probability.RegCoeffField.Endomorphisms
import SpontaneousStochasticity.Grad.StationarySmoothing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Homogenization.Probability.OriginCubeSymmetry
import SpontaneousStochasticity.Interfaces.Invariance
import SpontaneousStochasticity.Invariance.Exhaustion
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Order.MonotoneConvergence
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.Reversal.Evaluation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Shell.Actions
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UrysohnsLemma
import SpontaneousStochasticity.Viscous.Assembly.Law
import SpontaneousStochasticity.Invariance.ViscousContinuity
import SpontaneousStochasticity.Markov.TestError
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Markov.PathMeasurability
import Mathlib.Topology.UniformSpace.CompactConvergence
import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Closed.EventSupport
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import SpontaneousStochasticity.Invariance.WholeSpaceL2
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import SpontaneousStochasticity.Markov.FiniteRestart
import MarkovProcess.Restart.CountableStoppingRestartMeasure
import MarkovProcess.Path.StoppingTimeDyadicCeiling
import Mathlib.Probability.Kernel.MeasurableLIntegral
import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Interfaces.Gridselect
import SpontaneousStochasticity.Interfaces.Killedgraph
import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Interfaces.Lpselect
import SpontaneousStochasticity.LimitSelection.CubeData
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
import SpontaneousStochasticity.Cellpair.GeometricSum
import Mathlib.Analysis.SpecificLimits.Normed
import SpontaneousStochasticity.Cellpair.OpenTelescope
import SpontaneousStochasticity.Cellpair.TrialEnergy
import SpontaneousStochasticity.Gauge.Covariance
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import SpontaneousStochasticity.Current.DyadicIndex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import SpontaneousStochasticity.Current.StreamTest
import SpontaneousStochasticity.Current.WeakBounds
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Closed.StrongL2
import SpontaneousStochasticity.Strongrate.SampleBounds
import SpontaneousStochasticity.Current.Divergence
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Smoothrate.ViscousOperator
import SpontaneousStochasticity.Trace.Extension
import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import SpontaneousStochasticity.CurrentOperatorLimit.FourierGradient
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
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
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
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

import MarkovProcess.Path.ExitTimeShift
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import SpontaneousStochasticity.Tight.GridSelection
import SpontaneousStochasticity.Modulus.StreamBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.TimeGrid
import Mathlib.Data.Finset.Lattice.Fold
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
import SpontaneousStochasticity.Scalar.Orbits
import SpontaneousStochasticity.Scalar.Scalar
import SpontaneousStochasticity.Scalar.StrongLimit
import SpontaneousStochasticity.Scalar.Uniqueness
import SpontaneousStochasticity.Energyform.EnergyIdentity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong convergence and energy of the stationary viscous resolvents

The whole-space weak resolvent is represented by the Laplace transform of
the viscous path semigroup. At each positive time the scalar strong limit
identifies the limiting orbit. Contractivity supplies one integrable bound
on the exponentially weighted orbits for all viscosities.

The energy convergence uses the scalar weak energy identity. Its pairing
and squared value norm are continuous in the whole-space scalar class.
The gradient class enters through its viscosity-weighted norm.
-/

public section

namespace SpontaneousStochasticity.Coverage

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set
open Interfaces.Energyform Interfaces.Invariance
open scoped NNReal RealInnerProductSpace Topology

variable {d : ℕ}

/-- Dominate the Laplace integrands by the exponential weight times the
norm of the datum. The measure is restricted to positive times, where the
fixed-time convergence hypothesis applies. -/
private theorem stationary_laplace_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {S : StronglyContinuousContractionSemigroup E}
    {V : ι → StronglyContinuousContractionSemigroup E}
    (lam : PositiveShift) (f : E)
    (h : ∀ t : ℝ≥0, 0 < t → Tendsto (fun i => V i t f) l (𝓝 (S t f))) :
    Tendsto (fun i => (V i).resolvent lam f) l (𝓝 (S.resolvent lam f)) := by
  simp only [StronglyContinuousContractionSemigroup.resolvent_apply]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => Real.exp (-(lam : ℝ) * t) * ‖f‖)
  · exact .of_forall fun i => ((V i).integrableOn_laplaceIntegrand lam.2 f).aestronglyMeasurable
  · exact .of_forall fun i => ae_of_all _ fun t => (V i).norm_laplaceIntegrand_le lam f t
  · exact (exp_neg_integrableOn_Ioi 0 lam.2).mul_const _
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact (h t.toNNReal (by exact_mod_cast Real.toNNReal_pos.mpr ht')).const_smul _

/-- The weak energy identity passes to any strong limit of viscous resolvents.
The pairing is evaluated using the continuous linear functional represented by
the datum in real whole-space L². -/
theorem stationary_energy_tendsto (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (lam : PositiveShift) (f u : ScalarL2 (Set.univ : Set (Vec d)))
    (uNu : Ioi (0 : ℝ) → ScalarL2 (Set.univ : Set (Vec d)) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hweak : ∀ nu, isWholeSpaceWeakResolvent hg j nu lam f (uNu nu))
    (hconv : Tendsto (fun nu => (uNu nu).1)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u)) :
    Tendsto (fun nu => nu.1 * ‖(uNu nu).2‖ ^ 2)
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 ((∫ x, f x * u x) - (lam : ℝ) * ‖u‖ ^ 2)) := by
  have hp (v : ScalarL2 (Set.univ : Set (Vec d))) :
      inner ℝ f v = ∫ x, f x * v x := by
    rw [scalarInner_eq_integral, Measure.restrict_univ]
  rw [← hp]
  have hpair := ((InnerProductSpace.toDual ℝ _ f).continuous.tendsto u).comp hconv
  have h := hpair.sub ((hconv.norm.pow 2).const_mul (lam : ℝ))
  refine h.congr fun nu => ?_
  change inner ℝ f (uNu nu).1 - (lam : ℝ) * ‖(uNu nu).1‖ ^ 2 = _
  rw [hp]
  have he := Energyform.dissResolventEnergyStmt_cond d hd gamma hg j nu lam lam.2 f
    (uNu nu) (hweak nu)
  linarith only [he]

end SpontaneousStochasticity.Coverage
