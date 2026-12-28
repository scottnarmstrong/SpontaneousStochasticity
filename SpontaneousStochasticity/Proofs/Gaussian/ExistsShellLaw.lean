module

public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import Mathlib.Analysis.Calculus.ContDiff.Defs
import SpontaneousStochasticity.Deductions.Results.AdditionalRoots

/-! Proof of existence of shell laws with small prescribed disorder. -/

public section

namespace SpontaneousStochasticity.Proofs

open MeasureTheory

theorem exists_shellLaw (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ∃ P : ProbabilityMeasure (ShellSequence d), ShellLaw d gamma cstar P :=
  SpontaneousStochasticity.Deductions.Results.exists_shellLaw d hd

end SpontaneousStochasticity.Proofs
