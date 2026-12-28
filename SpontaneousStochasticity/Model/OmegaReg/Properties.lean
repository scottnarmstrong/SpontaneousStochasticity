module

public import SpontaneousStochasticity.Statements.Defs.OmegaReg
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.SignInvariant
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Model.OmegaReg.Invariance

/-! # Measure and symmetries of the regularity event -/

public section

namespace SpontaneousStochasticity.Model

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
  ⟨Model.omegaReg_measurableSet gamma, Model.omegaReg_measure_eq_one P hP,
    Model.omegaReg_signInvariant, Model.omegaReg_translate_iff, Model.omegaReg_dilate_iff⟩

end SpontaneousStochasticity.Model
