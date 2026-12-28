module

public import SpontaneousStochasticity.Statements.Defs.ShellSequence
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The sequence law with independent shells, the `n`th distributed as the zero shell rescaled by
`triadicScale gamma n`. -/
@[expose] noncomputable def shellSequenceLawOf {d : ℕ} (gamma : ℝ)
    (mu : ProbabilityMeasure (ShellField d)) : ProbabilityMeasure (ShellSequence d) :=
  ⟨Measure.infinitePi fun n : ℤ => (mu.map (ShellField.triadicScale gamma n)).toMeasure,
    inferInstance⟩

end SpontaneousStochasticity.Gaussian
