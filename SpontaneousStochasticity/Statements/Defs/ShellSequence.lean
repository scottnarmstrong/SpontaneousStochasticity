module

public import Algsuperdiff.Frozen.Assumptions.ShellLawPrefix

/-! # The canonical shell sample -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

/-- The canonical bi-infinite sequence of ABK shell fields. -/
abbrev ShellSequence (d : ℕ) :=
  ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d

end SpontaneousStochasticity
