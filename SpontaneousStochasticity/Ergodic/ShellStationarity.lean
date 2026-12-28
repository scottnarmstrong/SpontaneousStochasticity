module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.IdentDistrib
public import Homogenization.Geometry.Translation
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import Algsuperdiff.Section3.Cutoff.Symmetry

/-! # Lattice translations on the shell sequence space -/

public section

namespace SpontaneousStochasticity.Ergodic

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory

variable {d : ℕ}

/-- The standing shell law is invariant under every spatial translation. -/
theorem shellLaw_measurePreserving_translate {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P) (y : Vec d) :
    MeasurePreserving (ShellField.translateSequence y) P.toMeasure P.toMeasure := by
  obtain ⟨hPrefix, j1, j2, j3, j4, _⟩ := hP
  exact ⟨ShellField.measurable_translateSequence y,
    Algsuperdiff.Section3.Cutoff.sequenceLaw_stationary
      { nu := 1
        nu_pos := zero_lt_one
        gamma := gamma
        P := P
        shellPrefix := hPrefix
        J1 := j1
        J2 := j2
        J3 := j3
        J4 := j4 } y⟩

end SpontaneousStochasticity.Ergodic
