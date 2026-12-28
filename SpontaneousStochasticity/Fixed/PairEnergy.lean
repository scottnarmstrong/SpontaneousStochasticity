module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Fixed.Depth
public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Grad.AffineRealization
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
import SpontaneousStochasticity.Grad.AdjointField
import SpontaneousStochasticity.Affine.OpenCubeExcess
import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding
import Homogenization.PDE.Harmonic
import SpontaneousStochasticity.Tiling.CubeCoordinates
import SpontaneousStochasticity.Fixed.ConcentricIteration
import SpontaneousStochasticity.Fixed.CorrectorOscillation
import SpontaneousStochasticity.Fixed.Depth
import SpontaneousStochasticity.Fixed.BaseEnergy
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Casts
import SpontaneousStochasticity.Fixed.ShellDepth
import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-! # The pair of stationary energies at one common depth -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section4.Support (slopeMagnitude)
open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad
open scoped ENNReal

/-- The probability-space energy integrand for the pair of orientations is
integrable, and its spatial average is the energy of the fixed-cutoff interface. -/
theorem fixed_pair_energy_integrable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (e : Vec d) (F Ft : ShellGradientL2 P) :
    Integrable (fun ω => ‖HilbertVec.ofVec e + F ω‖ ^ 2 +
      ‖HilbertVec.ofVec e + Ft ω‖ ^ 2) P.toMeasure := by
  have h (W : ShellGradientL2 P) :
      MemLp (fun ω => HilbertVec.ofVec e + W ω) 2 P.toMeasure :=
    (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp W)
  exact ((memLp_two_iff_integrable_sq_norm (h F).aestronglyMeasurable).mp (h F)).add
    ((memLp_two_iff_integrable_sq_norm (h Ft).aestronglyMeasurable).mp (h Ft))

private theorem fixed_pair_energy_normSq {d : ℕ} (e : Vec d) (g : HilbertVec d) :
    vecNormSq (e + g.toVec) = ‖HilbertVec.ofVec e + g‖ ^ 2 := by
  rw [HilbertVec.norm_sq_eq_sum_sq, vecNormSq, vecDot]
  apply Finset.sum_congr rfl
  intro i _
  exact (pow_two _).symm

end SpontaneousStochasticity.Fixed
