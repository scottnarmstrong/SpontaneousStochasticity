module

import SpontaneousStochasticity.Proofs.Gaussian.ExistsShellLaw
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Non-vacuity of the standing shell-law assumptions: in every dimension `d ≥ 2` there is `c0 > 0` such that
every `c* ∈ (0, c0]` and every `gamma ∈ (0, 1/4]` admit a shell law. -/
theorem exists_shellLaw (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ∃ P : ProbabilityMeasure (ShellSequence d), ShellLaw d gamma cstar P :=
  by exact SpontaneousStochasticity.Proofs.exists_shellLaw d hd

end SpontaneousStochasticity.Gaussian
