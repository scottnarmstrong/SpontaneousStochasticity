module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.BlockExpansion.Matrix.Basis
import SpontaneousStochasticity.BlockExpansion.Matrix.Entries
import SpontaneousStochasticity.BlockExpansion.Matrix.Norm
import SpontaneousStochasticity.BlockExpansion.Matrix.Sums

/-! # The matrix of localized affine-trace pairings in Proposition 5.3 -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Interfaces.Contract Pairing
open scoped ENNReal Matrix.Norms.Elementwise

namespace Matrix

theorem scalar_term {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (N : ℝ) :
    N * |(3 : ℝ)^(-(d : ℤ)) * (signedDerivative hP m ν / (effectiveDiffusivity P hP m ν : ℝ))| =
      (3 : ℝ)^(-(d : ℤ)) * N * cutoffSensitivity P hP m ν := by
  unfold signedDerivative viscosityProfile cutoffSensitivity
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ)^(-(d : ℤ))),
    abs_of_nonneg ν.2.le, abs_of_nonneg (effectiveDiffusivity P hP m ν).2.le]
  ring

end Matrix

end SpontaneousStochasticity.BlockExpansion
