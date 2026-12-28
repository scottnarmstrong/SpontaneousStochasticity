module

public import SpontaneousStochasticity.Statements.Defs.OmegaReg
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.SignInvariant
import SpontaneousStochasticity.Deductions.Results.Main

/-! # Measure and symmetries of the regularity event -/

public section

namespace SpontaneousStochasticity.Proofs

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory

/-- Measurability, full probability and the sample symmetries of the regularity event. -/
theorem omegaReg_properties {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) :
    MeasurableSet (OmegaReg d gamma) ∧ P.toMeasure (OmegaReg d gamma) = 1 ∧
    SignInvariant (OmegaReg d gamma) ∧
    (∀ (v : Vec d) (j : ShellSequence d),
      ShellField.translateSequence v j ∈ OmegaReg d gamma ↔ j ∈ OmegaReg d gamma) ∧
    ∀ (l : ℤ) (j : ShellSequence d),
      (fun n : ℤ => ShellField.triadicScale gamma (-l) (j (n + l))) ∈ OmegaReg d gamma ↔
        j ∈ OmegaReg d gamma :=
  SpontaneousStochasticity.Deductions.Results.omegaReg_properties P hP

end SpontaneousStochasticity.Proofs
