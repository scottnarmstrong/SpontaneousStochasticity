module

public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section3.Cutoff.Limit
public import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Algebra.Order.Floor.Ring

/-! # The three block coefficients

On the common regularity event, add the upper block to the cutoff and
insert the lower block with either sign. The finite upper increment is
also defined on the whole sample space.
-/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ}

/-- The integer block width `⌊c₁ γ⁻¹ᐟ²⌋`. -/
@[expose] noncomputable def blockWidth (c1 gamma : ℝ) : ℤ :=
  ⌊c1 * (Real.sqrt gamma)⁻¹⌋

/-- The neutral coefficient adds only the upper increment. -/
@[expose] noncomputable def neutralBlockCoefficient (hg : 0 < gamma) (nu : ℝ)
    (m h h0 : ℤ) (j : OmegaReg d gamma) (x : Vec d) : Mat d :=
  coefficientCutoff nu m (Gauge.cutoffSampleOfOmegaReg hg j) x +
    finiteShellIncrement j.1 (m + h0) (m + h) x

/-- The positive block coefficient restores the lower increment. -/
@[expose] noncomputable def positiveBlockCoefficient (hg : 0 < gamma) (nu : ℝ)
    (m h h0 : ℤ) (j : OmegaReg d gamma) (x : Vec d) : Mat d :=
  neutralBlockCoefficient hg nu m h h0 j x + finiteShellIncrement j.1 m (m + h0) x

/-- The negative block coefficient restores the lower increment with reversed sign. -/
@[expose] noncomputable def negativeBlockCoefficient (hg : 0 < gamma) (nu : ℝ)
    (m h h0 : ℤ) (j : OmegaReg d gamma) (x : Vec d) : Mat d :=
  neutralBlockCoefficient hg nu m h h0 j x - finiteShellIncrement j.1 m (m + h0) x

/-- Restoring both increments with positive sign gives the cutoff at `m+h`. -/
theorem positiveBlockCoefficient_eq_cutoff (hg : 0 < gamma) (nu : ℝ)
    (m h h0 : ℤ) (hh0 : 0 ≤ h0) (hh : h0 ≤ h) (j : OmegaReg d gamma) (x : Vec d) :
    positiveBlockCoefficient hg nu m h h0 j x =
      coefficientCutoff nu (m + h) (Gauge.cutoffSampleOfOmegaReg hg j) x := by
  let ω := Gauge.cutoffSampleOfOmegaReg hg j
  have h₀ := congrArg (fun a : RegCoeffField d => a x)
    (cutoff_add_finiteShellIncrement ω (show m ≤ m + h0 by omega))
  have h₁ := congrArg (fun a : RegCoeffField d => a x)
    (cutoff_add_finiteShellIncrement ω (show m + h0 ≤ m + h by omega))
  change cutoff m ω x + finiteShellIncrement j.1 m (m + h0) x = cutoff (m + h0) ω x at h₀
  change cutoff (m + h0) ω x + finiteShellIncrement j.1 (m + h0) (m + h) x =
    cutoff (m + h) ω x at h₁
  rw [positiveBlockCoefficient, neutralBlockCoefficient, coefficientCutoff_apply,
    coefficientCutoff_apply]
  change ((nu • (1 : Mat d) + cutoff m ω x) + finiteShellIncrement j.1 (m + h0) (m + h) x) +
    finiteShellIncrement j.1 m (m + h0) x = nu • (1 : Mat d) + cutoff (m + h) ω x
  rw [← h₁, ← h₀]
  abel

/-- The upper increment divided by the effective diffusivity at the lower cutoff. -/
@[expose] noncomputable def normalizedUpperBlock (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ)
    (j : ShellSequence d) (x : Vec d) : Mat d :=
  (effectiveDiffusivity P hP m nu : ℝ)⁻¹ • finiteShellIncrement j (m + h0) (m + h) x

/-- The neutral block is the cutoff plus the normalized upper increment
multiplied by the cutoff diffusivity. -/
theorem neutralBlockCoefficient_eq_normalized (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (hg : 0 < gamma)
    (m h h0 : ℤ) (j : OmegaReg d gamma) (x : Vec d) :
    neutralBlockCoefficient hg nu.1 m h h0 j x =
      coefficientCutoff nu.1 m (Gauge.cutoffSampleOfOmegaReg hg j) x +
        (effectiveDiffusivity P hP m nu : ℝ) • normalizedUpperBlock P hP nu m h h0 j.1 x := by
  rw [neutralBlockCoefficient, normalizedUpperBlock, smul_smul,
    mul_inv_cancel₀ (effectiveDiffusivity P hP m nu).2.ne', one_smul]

/-- Scaled first and second derivative suprema of a matrix field on a
translated cube of side length `3^ell`. -/
@[expose] noncomputable def blockDerivativeSize (ell : ℤ) (z : Vec d)
    (f : Vec d → Mat d) : ℝ :=
  let Q := openCube z ((3 : ℝ) ^ ell)
  (3 : ℝ) ^ ell * (⨆ x : Q, ShellField.matrixDerivativeNorm (fderiv ℝ f x.1)) +
    (3 : ℝ) ^ (2 * ell) *
      (⨆ x : Q, ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ f) x.1))

/-- The upper block's scaled derivative size on the origin cube of scale `m+3`. -/
@[expose] noncomputable def upperBlockDerivativeSize (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ)
    (j : ShellSequence d) : ℝ :=
  blockDerivativeSize (m + 3) 0 (normalizedUpperBlock P hP nu m h h0 j)

end SpontaneousStochasticity.Blocks
