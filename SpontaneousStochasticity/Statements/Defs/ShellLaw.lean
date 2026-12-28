module

public import SpontaneousStochasticity.Statements.Defs.ShellSequence
public import Algsuperdiff.Section3.Disorder.Cstar

/-! # The standing shell-law assumptions -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 MeasureTheory

/-- The viscosity-independent shell-law assumptions, with the prescribed J4 normalization. -/
@[expose] def ShellLaw (d : ℕ) (gamma cstar : ℝ)
    (P : ProbabilityMeasure (ShellSequence d)) : Prop :=
  ∃ (hPrefix : ShellLawPrefix d gamma P) (j1 : ShellLawJ1 d P)
    (j2 : ShellLawJ2 d P) (j3 : ShellLawJ3 d P)
    (j4 : ShellLawJ4 d P hPrefix.dimension j1 j2),
    Disorder.cstar
      ({ nu := 1
         nu_pos := zero_lt_one
         gamma := gamma
         P := P
         shellPrefix := hPrefix
         J1 := j1
         J2 := j2
         J3 := j3
         J4 := j4 } : ABKModel d) = cstar

end SpontaneousStochasticity
