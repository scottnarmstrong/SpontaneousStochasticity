module

public import SpontaneousStochasticity.Statements.Defs.ShellSequence

/-! # Sign invariance of shell events -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions

/-- Invariance under negation of the entire shell sequence. -/
@[expose] def SignInvariant {d : ℕ} (A : Set (ShellSequence d)) : Prop :=
  ∀ j : ShellSequence d, ShellField.negateSequence j ∈ A ↔ j ∈ A

end SpontaneousStochasticity
