module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Inviscid spreading length -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open scoped NNReal

/-- The inviscid spreading length at nonnegative time, with the shell-strength
normalization. -/
@[expose] noncomputable def inviscidSpreadingLength {gamma cstar : ℝ}
    (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (_hcstar : 0 < cstar)
    (t : ℝ≥0) : ℝ :=
  Real.rpow (Real.sqrt (cstar / gamma) * (t : ℝ)) (1 / (2 - gamma))

end SpontaneousStochasticity
