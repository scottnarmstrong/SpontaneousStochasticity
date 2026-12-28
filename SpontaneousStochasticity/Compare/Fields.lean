module

public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.EuclideanProjection.Extension
public import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! # The truncated comparison coefficient

This file defines the radial map and the normalization of the shell variance
for the comparison field.
-/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ}

/-- The clipping radius from the operator norm of the Euclidean L⁶⁴ projection. -/
@[expose] noncomputable def comparisonRadius (hd : 2 ≤ d) : ℝ :=
  min (1 / 10) (1 / (4 * ‖EuclideanProjection.euclideanGradientProjection64 hd‖))

/-- Radial clipping in the Frobenius norm. -/
@[expose] noncomputable def comparisonClip (psi : ℝ → ℝ) (rho : ℝ) (A : Mat d) : Mat d :=
  psi (matrixFrobeniusNorm A / rho) • A

/-- The clipped normalized upper block, defined on all samples. -/
@[expose] noncomputable def clippedUpperBlock (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ)
    (hd : 2 ≤ d) (psi : ℝ → ℝ) (j : ShellSequence d) (x : Vec d) : Mat d :=
  comparisonClip psi (comparisonRadius hd) (Blocks.normalizedUpperBlock P hP nu m h h0 j x)

/-- The comparison coefficient with varying symmetric part. -/
@[expose] noncomputable def comparisonCoefficient (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ)
    (hd : 2 ≤ d) (psi : ℝ → ℝ) (s : ℝ) (j : ShellSequence d) (x : Vec d) : Mat d :=
  s • (1 : Mat d) + (effectiveDiffusivity P hP m nu : ℝ) •
    clippedUpperBlock P hP nu m h h0 hd psi j x

/-- The scalar variance of the projected, untruncated upper block. -/
@[expose] noncomputable def comparisonVariance (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) : ℝ :=
  cstar * Real.log 3 * (effectiveDiffusivity P hP m nu : ℝ) ^ (-2 : ℤ) *
    ∑ k ∈ Finset.Ioc (m + h0) (m + h), (3 : ℝ) ^ (2 * gamma * (k : ℝ))

end SpontaneousStochasticity.Compare
