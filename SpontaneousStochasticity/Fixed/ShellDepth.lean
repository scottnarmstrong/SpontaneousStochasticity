module

public import SpontaneousStochasticity.Fixed.Depth
public import SpontaneousStochasticity.Defect.Class
public import SpontaneousStochasticity.Ergodic.ShellStationarity
import SpontaneousStochasticity.Fixed.DefectMeasurability
import SpontaneousStochasticity.Defect.Transpose

/-! # The measurable, covariant finite-cutoff depth on the shell space -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad

/-- Countable testing on the original shell σ-algebra gives a measurable
depth at each center. Sample translation shifts the center and negating
the skew part leaves the same pointwise depth, even at infinity. -/
theorem fixed_finiteRange_depth_geometry {d : ℕ} [NeZero d]
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (r : ℤ) (s : {v : ℝ // 0 < v}) (α δ : ℝ) :
    let X (z : Vec d) (ω : ShellSequence d) := fixedCutoffDepth r α δ fun j =>
      HomogenizationErrorOnCube (originCube d j) (1 / 32) .infinity (.finite 2)
        (Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)) (scalarMatrix s.1)
    (∀ z, Measurable (X z)) ∧
      (∀ z v ω, X (z + v) ω = X z (ShellField.translateSequence v ω)) ∧
      ∀ z ω, (fixedCutoffDepth r α δ fun j =>
        HomogenizationErrorOnCube (originCube d j) (1 / 32) .infinity (.finite 2)
          (Defect.finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν
            (ShellField.translateSequence z ω)) (scalarMatrix s.1)) = X z ω := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · intro z
    apply measurable_fixedCutoffDepth
    intro j
    exact (measurable_fixed_finiteRange_defect hκ ν (originCube d j) (by norm_num) s.1).comp
      (ShellField.measurable_translateSequence z)
  · intro z v ω
    have h : ShellField.translateSequence (z + v) ω =
        ShellField.translateSequence z (ShellField.translateSequence v ω) := by
      funext k
      apply ShellField.ext
      intro x
      simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]
    exact congrArg (fun t => fixedCutoffDepth r α δ fun j =>
      HomogenizationErrorOnCube (originCube d j) (1 / 32) .infinity (.finite 2)
        (Defect.finiteRangeCoeffFamily hκ ν t) (scalarMatrix s.1)) h
  · intro z ω
    exact congrArg (fixedCutoffDepth r α δ) (funext fun j =>
      (Defect.finiteCutoff_sample_gauges_neg hκ ν (originCube d j) (1 / 32) s
        (ShellField.translateSequence z ω)).2)

end SpontaneousStochasticity.Fixed
