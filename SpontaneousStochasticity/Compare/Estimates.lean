module

public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Compare.Equation
public import SpontaneousStochasticity.Compare.Variance
public import SpontaneousStochasticity.Grad.Realization

public import SpontaneousStochasticity.Compare.Translation
public import SpontaneousStochasticity.EuclideanProjection.Extension
import SpontaneousStochasticity.Riesz.EuclideanProjectionNorm
import SpontaneousStochasticity.Compare.Equation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import SpontaneousStochasticity.Riesz.InvariantPotential
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import SpontaneousStochasticity.Compare.Clipping
import SpontaneousStochasticity.EuclideanProjection.CompactTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SpontaneousStochasticity.Compare.Translation
import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Grad.PotentialSpace
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Homogenization.Sobolev.WeakDerivatives
import Homogenization.Sobolev.Foundations.H1Graph.Preliminaries
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import SpontaneousStochasticity.Grad.WeakLimits
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Compare.Fields
import Mathlib.Analysis.Calculus.MeanValue
import SpontaneousStochasticity.Blocks.FieldClass
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Blocks.RestrictionIndependence
import SpontaneousStochasticity.Blocks.ValueMoments
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import SpontaneousStochasticity.Blocks.LipschitzGauge
import SpontaneousStochasticity.Blocks.DerivativeMoments
import SpontaneousStochasticity.Blocks.Fields
import Homogenization.Probability.IndependentSums.WeakOrlicz
import SpontaneousStochasticity.Blocks.ShellScale
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import SpontaneousStochasticity.Compare.Variance

import SpontaneousStochasticity.Riesz.EuclideanNormComparison
import SpontaneousStochasticity.Riesz.StationaryLpBound
import SpontaneousStochasticity.Riesz.ProjectedShellMoment

/-! # Comparison estimates from stationary Riesz bounds -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory EuclideanProjection
open scoped ENNReal NNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem comparisonVariance_eq_norm_sq
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v})
    (m h h0 : ℤ) (e : Vec d) (he : vecNorm e = 1) :
    ‖comparisonProjection P (comparisonUpperForcing hP nu m h h0 e he)‖ ^ 2 =
      comparisonVariance P hP nu m h h0 :=
  comparisonVariance_eq_norm_sq_cond
    Riesz.shellPotentialProjection_shellForcing_norm_sq_eq
    hP nu m h h0 e he

end SpontaneousStochasticity.Compare
