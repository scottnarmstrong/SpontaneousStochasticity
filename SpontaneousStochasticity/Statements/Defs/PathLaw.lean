module

public import Homogenization.Ambient.Basic
public import MarkovProcess.Path.Polish
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # The Euclidean continuous-path probability carrier -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

/-- Probability laws on the Euclidean continuous-path space with the compact-open topology. -/
abbrev PathLaw (d : ℕ) :=
  MeasureTheory.ProbabilityMeasure (MarkovProcess.ContinuousPath (Homogenization.Vec d))

end SpontaneousStochasticity
