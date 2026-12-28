module

import SpontaneousStochasticity.Deductions.Mixed.Main
import SpontaneousStochasticity.Deductions.Flux.Cutoff
public import SpontaneousStochasticity.Diffstat.Viscosity
import SpontaneousStochasticity.Diffstat.Gradients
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
import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.Grad.FluxRealization
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import SpontaneousStochasticity.Grad.Realization
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.Holder

/-! # The mixed stationary pairing and the effective viscosity derivative -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Grad Diffstat Filter Set
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- At one viscosity the stationary pairing between two unit slopes is
their dot product times the effective viscosity derivative. -/
theorem dirichlet_stationary_mixed_mean (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (e e' : Vec d) (he : vecNormSq e = 1) (he' : vecNormSq e' = 1) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e'
    let He := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    (∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e' + H ω⟫_ℝ ∂P.toMeasure) =
      vecDot e e' * ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + He ω⟫_ℝ ∂P.toMeasure :=
  Deductions.Mixed.dirichlet_stationary_mixed_mean
    (Deductions.Flux.stationaryGradients BlockExpansion.fluxTest
      Deductions.Flux.meanDefectResponse Deductions.Flux.cutoffDefectLimit)
    Diffstat.effectiveDiffusivity_hasDerivAt_energy hP m ν e e' he he'

end SpontaneousStochasticity.Dirmean
