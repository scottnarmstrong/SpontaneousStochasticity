module

import SpontaneousStochasticity.Deductions.Flux.Cutoff
public import SpontaneousStochasticity.Diffstat.Gradients
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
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
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import SpontaneousStochasticity.Grad.Realization
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The viscosity derivative of the effective diffusivity -/

public section

namespace SpontaneousStochasticity.Diffstat

open Homogenization MeasureTheory Grad Filter Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- At every cutoff and unit slope, the effective diffusivity is C¹ on positive
viscosities. Its derivative and the two energies use stationary gradients
of the original and transposed coefficients on the same shell probability space. -/
theorem effectiveDiffusivity_viscosity (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (e : Vec d) (he : vecNormSq e = 1) :
    let S (ν : ℝ) := if hν : 0 < ν then (effectiveDiffusivity P hP m ⟨ν, hν⟩ : ℝ) else 0
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    ContDiffOn ℝ 1 S (Ioi 0) ∧
      ∀ ν : {v : ℝ // 0 < v},
        let F := stationaryCorrection hP hκ ν e
        let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
        HasDerivAt S (∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure) ν.1 ∧
          ν.1 * (∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure) =
            (effectiveDiffusivity P hP m ν : ℝ) ∧
          ν.1 * (∫ w, ‖HilbertVec.ofVec e + H w‖ ^ 2 ∂P.toMeasure) =
            (effectiveDiffusivity P hP m ν : ℝ) :=
  Deductions.Flux.effectiveDiffusivity_viscosity BlockExpansion.fluxTest
    Deductions.Flux.meanDefectResponse Deductions.Flux.cutoffDefectLimit hP m e he

/-- The derivative and both energy identities at a specified positive viscosity. -/
theorem effectiveDiffusivity_hasDerivAt_energy (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (he : vecNormSq e = 1) :
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    HasDerivAt S (∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure) ν.1 ∧
      ν.1 * (∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure) =
        (effectiveDiffusivity P hP m ν : ℝ) ∧
      ν.1 * (∫ w, ‖HilbertVec.ofVec e + H w‖ ^ 2 ∂P.toMeasure) =
        (effectiveDiffusivity P hP m ν : ℝ) :=
  (effectiveDiffusivity_viscosity hP m e he).2 ν

end SpontaneousStochasticity.Diffstat
