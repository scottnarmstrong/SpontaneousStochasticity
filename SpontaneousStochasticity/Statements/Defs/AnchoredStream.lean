module

public import SpontaneousStochasticity.Statements.Defs.OmegaReg

/-! # The anchored stream in the paper’s gauge -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization
open scoped Matrix.Norms.Elementwise

/-- The anchored matrix stream, subtracting shell values at the origin only at positive levels. -/
@[expose] noncomputable def anchoredStream {d : ℕ} {gamma : ℝ}
    (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (x : Vec d) : Mat d :=
  (∑' m : ℕ, j.1 (- (m : ℤ)) x) +
    ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0)

end SpontaneousStochasticity
